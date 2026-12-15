# ChainSelect: chain selection, UTXO flush and crash recovery in a blockchain node

A model of how a proof-of-work node chooses its best chain, writes its UTXO set to disk, and recovers after a
crash at any point. It abstracts the chainstate of the [Lataris](https://github.com/lataris-network/lataris)
full node, written in Rust (`crates/ltr-chain/src/chainstate.rs`, `crates/ltr-storage`). The comments at the
top of `ChainSelect.tla` map each part of the model to the code.

## What is modelled

- **Every block tree at once.** `Init` picks every tree of `N` blocks above genesis (each block's parent is a
  lower-numbered block), every assignment of valid and invalid, and every per-block work in `1..MaxWork`. One
  TLC run covers all of them.
- **Blocks arrive in any order**, headers first, including a child before its parent. An invalid block is
  either caught on arrival or only when it is connected.
- **Best-chain activation, one step at a time.** Select the most-work candidate, with ties going to the block
  seen first. Disconnect to the fork, then connect toward the target. On an invalid block, mark it and its
  descendants failed and select again.
- **Durability as the code has it.** Block and undo data are appended and fsynced before anything that points
  at them is written. The UTXO set and the best-block marker are flushed in one database transaction.
- **A crash at any step** loses memory and the OS cache. The restart rebuilds the active chain from the
  marker and the candidates from the block index, then activates again.

The UTXO set is represented by the set of blocks whose effects it holds. Two UTXO sets built from genesis are
equal exactly when they hold the same blocks.

## Properties

| Invariant | Meaning |
|---|---|
| `UtxoMatchesMarker` | the UTXO set on disk is exactly the state of the chain the best-block marker names |
| `MemoryMatchesActive` | while running, the in-memory UTXO view is the state of the active chain |
| `NoInvalidActive` | no invalid block is ever in the active chain or in the marker's chain |
| `MarkerRecoverable` | every block of the marker's chain has its block and undo data on disk |
| `FailedIsSound` | a block is marked failed only if it or an ancestor is invalid |
| `IdleIsBest` | whenever the node is idle, its tip is the most-work fully stored valid chain, ties to the block seen first |

Under weak fairness of the node's steps and of restart, `ActivationEnds` and `RestartHappens` also hold.
With `IdleIsBest`, they give the recovery property: after the last crash, the node comes back, its
activation ends, and it is then on the most-work valid chain.

## Models

| Model | Expected result | What it shows |
|---|---|---|
| `ChainSelect.cfg` | success | all invariants and properties, `N = 3`, `MaxWork = 2` (about 154,000 distinct states, about 20 s) |
| `ChainSelect_n4.cfg` | success | the same with four blocks (about 695,000 distinct states, about 2 minutes) |
| `ChainSelect_nonatomic.cfg` | `UtxoMatchesMarker` violated | the UTXO set and the marker written in **two** transactions: a crash between them leaves a UTXO set that no marker describes |
| `ChainSelect_nosync.cfg` | `MarkerRecoverable` violated | appends **without** fsync: the marker can commit a chain whose bytes a crash still loses |
| `ChainSelect_reach_*.cfg` | the named invariant violated | reachability witnesses: each `No…` invariant claims a behaviour never happens (a failed connect, a reorg, a crash behind the best chain, a reorg across a restart), and TLC finds a trace where it does. This shows the passing models are not vacuous |

The two broken variants are the designs the constants `AtomicFlush` and `SyncedAppend` turn off. They are
the mistakes the code's single flush transaction and its fsync-before-index ordering exist to prevent.

## Not modelled

Pruning, UTXO snapshots, operator `invalidateblock`/`reconsiderblock`, header proof-of-work and anti-DoS
presync, peers and download scheduling, the mempool, I/O errors other than a crash, and torn writes inside the
database (its ACID guarantee is assumed). Chainwork is a small integer per block. The correctness of the UTXO
effects of `connect_block` and `disconnect_tip` is covered by the project's tests and fuzzing, not by this
model.

## Source

Copied from [`formal/tla/`](https://github.com/lataris-network/lataris/tree/main/formal/tla) in the Lataris
repository, where `scripts/formal.sh tla` runs every model. The design notes are in
[`docs/FORMAL.md`](https://github.com/lataris-network/lataris/blob/main/docs/FORMAL.md). MIT licence.
