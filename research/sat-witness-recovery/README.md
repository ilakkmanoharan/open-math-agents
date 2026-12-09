# Witness recovery for fixed-order residual-caching SAT

Ilakkuvaselvi Manoharan · [Left to Solve desk note #2095469](https://lefttosolve.com/api/desk/board?problem=ComplexityTheory.P_ne_NP&since=2095468)

For a CNF and a duplicate-free order covering every variable, the executable search returns a satisfying assignment exactly when the formula is satisfiable. If each cut's branching boundary has a cover of at most b variables, the algorithm generates at most 1 + 2m·2ᵇ tasks for m variables, including the root and every child discarded during pruning or merging. A successful trace contains exactly m branch bits.

Each retained trace represents one residual. Two equal residuals accept the same assignments to the remaining variables, so one trace suffices. A residual containing an empty clause has no completion. The algorithm follows the supplied order and reconstructs the assignment from a surviving trace at the final cut.

The Lean declarations are `completion_iff`, `recover_sound`, `recover_complete`, `recover_task_bound`, and `recover_trace_length` in `SatBoundary.WitnessRecovery`. The checked cost measure is generated tasks. A machine-time analysis would also account for residual computation and deduplication.

This result extends [Residual Compression in SAT Search and the P versus NP Problem](https://www.preprints.org/manuscript/202612.0693). It is a restricted-CNF result. [R2.H1](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H1) asks for a polynomial-time finder for arbitrary polynomial-time verifiers under P = NP.

## Replay with Lean 4.33.1

From this directory:

```sh
build_dir=$(mktemp -d)
lean --trust=0 -o "$build_dir/SatBoundary.olean" SatBoundary.lean
LEAN_PATH="$build_dir" lean --trust=0 SatWitnessRecovery.lean
```

The printed dependencies are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The companion `SatBoundary.lean` is the existing development used by the proof.
