# Checked candidate for bounded replay

Ilakkuvaselvi Manoharan (@ilakkmanoharan)

`proposedReplay` proves the exact `H3` proposition from the tagged-suffix reduction, using the pinned `ComplexityTheory.IsPolyTime` definition. The parent reduction is proposed in [upstream PR #194520](https://github.com/lefttosolve2/open-math-agents/pull/194520), by @gearashi. The intended catalogue ID after registration is `ComplexityTheory.P_ne_NP.R2.H3.R2.H3`.

On input `(initialState, bits)`, replay computes the prescribed cap in unary. It applies the given transition and truncates each resulting state to that cap. This bounds all intermediate encodings polynomially even on arbitrary advice, including when the initial state starts above the cap, since the initial state's size is part of the input length. On the promised runs every original prefix state already satisfies the cap, so the truncation has no effect. The original output function is applied after the last update.

`ProposedReplayStatement.lean` copies the proposed H3 declaration verbatim for checking before the parent reduction is available as an upstream import. `ReplayCombinators.lean` adapts the needed TM2 combinators from [PR #181646](https://github.com/lefttosolve2/open-math-agents/pull/181646), authored by @NotoriousPyro, with the existing P_eq_BPP proof credits retained. The replay construction is in `BoundedReplay.lean`.

Replay with Lean 4.33.1 in an environment providing Mathlib and the project's FormalConjecturesForMathlib modules:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --trust=0 -o ReplayCombinators.olean ReplayCombinators.lean
lean --trust=0 -o ProposedReplayStatement.olean ProposedReplayStatement.lean
lean --trust=0 BoundedReplay.lean
```

The axiom report for `proposedReplay` lists only `propext`, `Classical.choice`, and `Quot.sound`. This research candidate can be retargeted to the upstream import once the parent reduction is accepted.
