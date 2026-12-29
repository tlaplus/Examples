------------------------------ MODULE ChainSelect ------------------------------
(***************************************************************************)
(* Chain selection, the UTXO flush and crash/restart in Lataris's          *)
(* chainstate (crates/ltr-chain/src/chainstate.rs, crates/ltr-storage).    *)
(* A model for TLC; docs/FORMAL.md says what it covers and what it leaves  *)
(* out.                                                                    *)
(*                                                                         *)
(* The world is a tree of N blocks above genesis. Init picks EVERY tree    *)
(* (each block's parent is a lower-numbered block), EVERY validity         *)
(* assignment and EVERY per-block work in 1..MaxWork, so one TLC run       *)
(* checks all of them. A block's validity is unknown to the node until it  *)
(* checks it: an invalid block may be caught on arrival (check_block,      *)
(* contextual checks) or only when connected (inputs, signatures).         *)
(*                                                                         *)
(* What is durable, as in the code:                                        *)
(*  - the block index (headers, has-data, failed flags, seq): redb         *)
(*    transactions, Durability::Immediate (put_index);                     *)
(*  - block and undo bytes: FlatFiles::append, which fsyncs before it      *)
(*    returns, so before the index entry that points at them is written;   *)
(*  - the UTXO set and the best-block marker: one redb transaction         *)
(*    (write_coins_in), so both or neither.                                *)
(* Everything else (active chain, in-memory UTXO view, candidates) is lost *)
(* on a crash and rebuilt by Chainstate::open (load, then                  *)
(* activate_best_chain).                                                   *)
(*                                                                         *)
(* The UTXO set is modelled by the set of blocks whose effects it holds:   *)
(* a block's effects are a function of the block, so two UTXO sets built   *)
(* from genesis are equal exactly when they hold the same blocks.          *)
(*                                                                         *)
(* AtomicFlush and SyncedAppend are TRUE for the code. Setting either to   *)
(* FALSE models a broken implementation (coins and marker in two commits;  *)
(* appends without fsync); TLC must then find a violation, which shows the *)
(* invariants are not vacuous (ChainSelect_nonatomic.cfg,                  *)
(* ChainSelect_nosync.cfg).                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    N,            \* blocks above genesis
    MaxWork,      \* each block's work is in 1..MaxWork
    FlushEvery,   \* ChainConfig::flush_every_blocks
    AtomicFlush,  \* TRUE: coins and marker in one transaction (the code)
    SyncedAppend  \* TRUE: flat-file appends fsync before returning (the code)

ASSUME N \in Nat /\ N >= 1 /\ MaxWork \in Nat \ {0} /\ FlushEvery \in Nat \ {0}
ASSUME AtomicFlush \in BOOLEAN /\ SyncedAppend \in BOOLEAN

G    == 0          \* genesis
All  == 0..N
B    == 1..N
NONE == -1

VARIABLES
    \* The world: fixed by Init, never changed.
    parent, valid, work,
    \* Durable: block index (redb).
    index, stored, failed, seqOf, nextSeq,
    \* Durable or cached flat-file bytes (block data, undo data).
    dataDisk, dataCache, undoDisk, undoCache,
    \* Durable: UTXO set and best-block marker (redb).
    diskUtxo, marker,
    \* Volatile: the running node.
    up, busy, pend, active, memUtxo, cands, target, unflushed

world    == <<parent, valid, work>>
durable  == <<index, stored, failed, seqOf, nextSeq, dataDisk, undoDisk, diskUtxo, marker>>
volatile == <<dataCache, undoCache, up, busy, pend, active, memUtxo, cands, target, unflushed>>
vars     == <<world, durable, volatile>>

-----------------------------------------------------------------------------
(* Tree helpers. parent[b] < b, so the recursions end.                     *)

RECURSIVE ChainSeq(_)
ChainSeq(b) == IF b = G THEN <<G>> ELSE Append(ChainSeq(parent[b]), b)

Range(s) == {s[i] : i \in 1..Len(s)}
ChainSet(b) == Range(ChainSeq(b))

RECURSIVE CW(_)
CW(b) == IF b = G THEN 1 ELSE work[b] + CW(parent[b])   \* chainwork

Desc(h) == {x \in All : x /= h /\ h \in ChainSet(x)}

\* The block on the path from a to its descendant d that is a's child.
ChildToward(a, d) == CHOOSE c \in ChainSet(d) : c /= G /\ parent[c] = a

Tip == active[Len(active)]

\* [CHAIN-1] order: more work first, then the block seen first.
Before(c, d) == CW(c) > CW(d) \/ (CW(c) = CW(d) /\ seqOf[c] < seqOf[d])

MinOf(S) == CHOOSE c \in S : \A d \in S : c = d \/ Before(c, d)

\* Blocks whose data and all ancestors' data are stored and none failed
\* (Chainstate::linked).
Linked == {b \in All : ChainSet(b) \subseteq stored /\ ChainSet(b) \cap failed = {}}

Readable(b)     == b \in dataDisk \cup dataCache
UndoReadable(b) == b \in undoDisk \cup undoCache

\* The truth the node does not know: chains whose blocks are all valid.
AllValid(b) == \A a \in ChainSet(b) : a = G \/ valid[a]

\* The chain the node must end on: most work among fully stored valid chains,
\* ties to the block seen first.
BestTip == MinOf({c \in All : ChainSet(c) \subseteq stored /\ AllValid(c)})

-----------------------------------------------------------------------------
Init ==
    /\ parent \in {f \in [B -> All] : \A b \in B : f[b] < b}
    /\ valid  \in [B -> BOOLEAN]
    /\ work   \in [B -> 1..MaxWork]
    /\ index = {G} /\ stored = {G} /\ failed = {}
    /\ seqOf = [b \in All |-> 0] /\ nextSeq = 1
    /\ dataDisk = {G} /\ dataCache = {} /\ undoDisk = {} /\ undoCache = {}
    /\ diskUtxo = {G} /\ marker = G
    /\ up = TRUE /\ busy = FALSE /\ pend = FALSE
    /\ active = <<G>> /\ memUtxo = {G} /\ cands = {} /\ target = NONE
    /\ unflushed = 0

Idle == up /\ ~busy /\ ~pend

\* Write the in-memory UTXO view and the marker (Chainstate::flush). In the
\* code one redb transaction; the broken variant commits the coins, then the
\* marker in a second step (FlushMarker).
DoFlush ==
    /\ diskUtxo' = memUtxo
    /\ IF AtomicFlush
         THEN marker' = Tip /\ pend' = FALSE
         ELSE UNCHANGED marker /\ pend' = TRUE
    /\ unflushed' = 0

\* Append bytes to a flat file: durable at once when the append fsyncs.
WriteData(b) ==
    IF SyncedAppend
      THEN dataDisk' = dataDisk \cup {b} /\ UNCHANGED dataCache
      ELSE dataCache' = dataCache \cup {b} /\ UNCHANGED dataDisk
WriteUndo(b) ==
    IF SyncedAppend
      THEN undoDisk' = undoDisk \cup {b} /\ UNCHANGED undoCache
      ELSE undoCache' = undoCache \cup {b} /\ UNCHANGED undoDisk

\* Mark h FAILED and every known descendant FAILED_CHILD (mark_failed_from).
MarkFailed(h) ==
    LET F == {h} \cup (Desc(h) \cap index)
    IN  /\ failed' = failed \cup F
        /\ cands' = cands \ F

-----------------------------------------------------------------------------
(* Network input. The chainstate is behind one lock, so input waits until  *)
(* the previous call (and its activate_best_chain) has returned.           *)

\* A header (headers-first sync): stored in the index, no effect on the
\* active chain. A header whose parent is failed is stored as failed.
ReceiveHeader(b) ==
    /\ Idle
    /\ b \notin index /\ parent[b] \in index
    /\ index' = index \cup {b}
    /\ failed' = IF parent[b] \in failed THEN failed \cup {b} ELSE failed
    /\ UNCHANGED <<world, stored, seqOf, nextSeq, dataDisk, undoDisk, diskUtxo, marker,
                   volatile>>

\* A block (process_block). Its parent must be in the index (else an orphan,
\* not stored).
ReceiveBlock(b) ==
    /\ Idle
    /\ b \notin stored /\ b \notin failed /\ parent[b] \in index
    /\ \/ \* Parent known invalid: stored as FAILED_CHILD, not activated.
          /\ parent[b] \in failed
          /\ index' = index \cup {b} /\ failed' = failed \cup {b}
          /\ UNCHANGED <<stored, seqOf, nextSeq, dataDisk, dataCache, busy, cands>>
       \/ \* Invalid and caught before storing (check_block or contextual checks):
          \* store_failed marks it and its known descendants.
          /\ parent[b] \notin failed /\ ~valid[b]
          /\ index' = index \cup {b}
          /\ MarkFailed(b)
          /\ UNCHANGED <<stored, seqOf, nextSeq, dataDisk, dataCache, busy>>
       \/ \* Stored (valid, or invalid in a way only connecting finds): data
          \* appended, entry persisted with a new seq, linked, then
          \* activate_best_chain runs.
          /\ parent[b] \notin failed
          /\ stored' = stored \cup {b}
          /\ index' = index \cup {b}
          /\ seqOf' = [seqOf EXCEPT ![b] = nextSeq]
          /\ nextSeq' = nextSeq + 1
          /\ WriteData(b)
          /\ LET newly == {x \in All : ChainSet(x) \subseteq stored' /\ ChainSet(x) \cap failed = {}}
                          \ Linked
             IN  cands' = cands \cup {x \in newly : CW(x) >= CW(Tip)}
          /\ busy' = TRUE
          /\ UNCHANGED failed
    /\ UNCHANGED <<world, undoDisk, undoCache, diskUtxo, marker, up, pend, active, memUtxo,
                   target, unflushed>>

-----------------------------------------------------------------------------
(* activate_best_chain, one step at a time (a crash can fall between any   *)
(* two steps).                                                             *)

\* Pick the best candidate, or finish: drop candidates that cannot win, and
\* flush when flush_every_blocks changes are pending.
Select ==
    /\ up /\ busy /\ ~pend /\ target = NONE
    /\ IF cands /= {} /\ MinOf(cands) /= Tip /\ Before(MinOf(cands), Tip)
         THEN /\ target' = MinOf(cands)
              /\ UNCHANGED <<busy, cands, diskUtxo, marker, pend, unflushed>>
         ELSE /\ busy' = FALSE
              /\ cands' = {c \in cands : CW(c) >= CW(Tip)}
              /\ IF unflushed >= FlushEvery
                   THEN DoFlush
                   ELSE UNCHANGED <<diskUtxo, marker, pend, unflushed>>
              /\ UNCHANGED target
    /\ UNCHANGED <<world, index, stored, failed, seqOf, nextSeq, dataDisk, dataCache,
                   undoDisk, undoCache, up, active, memUtxo>>

\* The tip is not on the target's chain: disconnect it with its undo data;
\* it becomes a candidate again (disconnect_tip).
Disconnect ==
    /\ up /\ busy /\ target /= NONE
    /\ Tip \notin ChainSet(target)
    /\ Readable(Tip) /\ UndoReadable(Tip)
    /\ active' = SubSeq(active, 1, Len(active) - 1)
    /\ memUtxo' = memUtxo \ {Tip}
    /\ cands' = cands \cup {Tip}
    /\ unflushed' = IF unflushed < FlushEvery THEN unflushed + 1 ELSE unflushed
    /\ UNCHANGED <<world, durable, dataCache, undoCache, up, busy, pend, target>>

\* The tip is on the target's chain: connect the next block toward it. A
\* valid block is applied with its undo data written; an invalid one is
\* marked failed with its descendants and the target dropped (connect, then
\* mark_failed and break).
Connect ==
    /\ up /\ busy /\ target /= NONE
    /\ Tip \in ChainSet(target) /\ Tip /= target
    /\ LET h == ChildToward(Tip, target) IN
       /\ Readable(h)
       /\ IF valid[h]
            THEN /\ active' = Append(active, h)
                 /\ memUtxo' = memUtxo \cup {h}
                 /\ WriteUndo(h)
                 /\ target' = IF h = target THEN NONE ELSE target
                 /\ unflushed' = IF unflushed < FlushEvery THEN unflushed + 1 ELSE unflushed
                 /\ UNCHANGED <<failed, cands>>
            ELSE /\ MarkFailed(h)
                 /\ target' = NONE
                 /\ UNCHANGED <<active, memUtxo, undoDisk, undoCache, unflushed>>
    /\ UNCHANGED <<world, index, stored, seqOf, nextSeq, dataDisk, dataCache, diskUtxo, marker,
                   up, busy, pend>>

\* Second commit of the broken non-atomic flush.
FlushMarker ==
    /\ up /\ pend
    /\ marker' = Tip /\ pend' = FALSE
    /\ UNCHANGED <<world, index, stored, failed, seqOf, nextSeq, dataDisk, undoDisk, diskUtxo,
                   dataCache, undoCache, up, busy, active, memUtxo, cands, target, unflushed>>

\* A flush outside block processing (utxo_snapshot, utxo_set_info, shutdown).
FlushNow ==
    /\ Idle /\ diskUtxo /= memUtxo
    /\ DoFlush
    /\ UNCHANGED <<world, index, stored, failed, seqOf, nextSeq, dataDisk, undoDisk,
                   dataCache, undoCache, up, busy, active, memUtxo, cands, target>>

\* Without fsync the OS writes cached bytes back at some point.
Writeback ==
    /\ ~SyncedAppend
    /\ dataCache \cup undoCache /= {}
    /\ dataDisk' = dataDisk \cup dataCache /\ undoDisk' = undoDisk \cup undoCache
    /\ dataCache' = {} /\ undoCache' = {}
    /\ UNCHANGED <<world, index, stored, failed, seqOf, nextSeq, diskUtxo, marker,
                   up, busy, pend, active, memUtxo, cands, target, unflushed>>

-----------------------------------------------------------------------------
(* Crash and restart.                                                      *)

\* Power loss at any point: memory and the OS cache are gone.
Crash ==
    /\ up
    /\ up' = FALSE /\ busy' = FALSE /\ pend' = FALSE
    /\ active' = <<>> /\ memUtxo' = {} /\ cands' = {} /\ target' = NONE /\ unflushed' = 0
    /\ dataCache' = {} /\ undoCache' = {}
    /\ UNCHANGED <<world, durable>>

\* Chainstate::open: load the index, the active chain from the marker back
\* to genesis and the UTXO set on disk, rebuild the candidates, then
\* activate_best_chain.
Restart ==
    /\ ~up
    /\ up' = TRUE /\ busy' = TRUE /\ pend' = FALSE
    /\ active' = ChainSeq(marker)
    /\ memUtxo' = diskUtxo
    /\ cands' = {c \in Linked : CW(c) >= CW(marker)}
    /\ target' = NONE /\ unflushed' = 0
    /\ UNCHANGED <<world, durable, dataCache, undoCache>>

-----------------------------------------------------------------------------
Internal == Select \/ Disconnect \/ Connect \/ FlushMarker

Next ==
    \/ \E b \in B : ReceiveHeader(b) \/ ReceiveBlock(b)
    \/ Internal
    \/ FlushNow
    \/ Writeback
    \/ Crash
    \/ Restart

Spec == Init /\ [][Next]_vars /\ WF_vars(Internal) /\ WF_vars(Restart)

-----------------------------------------------------------------------------
(* Properties.                                                             *)

TypeOK ==
    /\ index \subseteq All /\ stored \subseteq index /\ failed \subseteq index
    /\ G \in stored /\ G \notin failed
    /\ marker \in All /\ diskUtxo \subseteq All
    /\ up \in BOOLEAN /\ busy \in BOOLEAN /\ pend \in BOOLEAN
    /\ target \in All \cup {NONE}

\* The UTXO set on disk is exactly the state of the chain the marker names.
UtxoMatchesMarker == diskUtxo = ChainSet(marker)

\* While running, the in-memory UTXO view is the state of the active chain,
\* and the active chain is a chain from genesis.
MemoryMatchesActive ==
    up => /\ Len(active) >= 1 /\ active = ChainSeq(Tip) /\ memUtxo = Range(active)

\* No invalid block is ever in the active chain or the marker's chain.
NoInvalidActive ==
    /\ AllValid(marker)
    /\ up => AllValid(Tip)

\* Every block the marker's chain holds can be read and undone after a crash.
MarkerRecoverable ==
    \A b \in ChainSet(marker) \ {G} : b \in dataDisk /\ b \in undoDisk

\* A block is marked failed only if it or an ancestor is invalid.
FailedIsSound == \A b \in failed : ~AllValid(b)

\* Whenever the node is idle (after any block, and after every restart's
\* activate_best_chain), its tip is the most-work valid chain it has the
\* data for, ties to the block seen first ([CHAIN-1]).
IdleIsBest == Idle => Tip = BestTip

-----------------------------------------------------------------------------
(* Reachability witnesses. Each is a state predicate TLC must be able to   *)
(* violate (ChainSelect_reach_<name>.cfg, one each): it shows the model  *)
(* reaches the situation, so the invariants above are checked there and   *)
(* do not pass only because the situation never happens.                  *)

\* A stored block is found invalid only when connected.
NoConnectFailure == ~(\E b \in failed : b \in stored)

\* A reorganisation: the node disconnects a block to reach a better chain.
NoReorg == ~(up /\ target /= NONE /\ Tip \notin ChainSet(target))

\* A crash leaves the marker behind the chain the node must reach, so the
\* restart's activation has work to do.
NoCrashBehindBest == ~(~up /\ BestTip /= marker)

\* A restart that must reorganise: the marker's chain is not an ancestor of
\* the chain the node must reach.
NoRestartReorg == ~(~up /\ marker \notin ChainSet(BestTip))

\* activate_best_chain ends unless the node crashes.
ActivationEnds == (up /\ busy) ~> (~busy \/ ~up)

\* A stopped node comes back.
RestartHappens == (~up) ~> up
=============================================================================
