# Conditional Cook–Levin bridge for `ComplexityTheory.P_ne_NP`

December 5, 2026. [LemmaPilot’s checked source and reproduction instructions](https://github.com/ilakkmanoharan/LemmaPilot/tree/codex/pnp-pigeonhole-replay/research/pnp-cook-levin-bridge).

Lean 4.33.1 checked Joshua Tan’s original-model Cook–Levin tableau on the
pinned Mathlib toolchain. The bridge imports the exact complexity
definitions from Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and replays AItoBit’s
`P ⊆ NP` proof. The inspected declarations depend on `propext`,
`Classical.choice` and `Quot.sound`.

`LemmaPilot.CookLevin.equalityFromTableau` proves `P = NP` given two
machine adapters and a polynomial-time decider for the concrete encoded
`ThreeSAT` language. One adapter transports the pinned NP verifiers into
the tableau model without changing the language, including the witness
bound. The other converts Tan’s dense tableau output to width-three
clauses with a polynomial-time machine. Both end-to-end adapters remain open.
`negTargetFromCNF` also checks the literal negation of the target with
explicit NP-hardness, width-reduction and decider hypotheses.

This is a research update for the existing fork draft. The equality route
remains conditional.


## Verifier transport progress

Lean checked the three-stack tagged-pair recoder with a transition bound of
`4 * n + 2` for `n` tagged input symbols, and its composition with the
pinned verifier machine. It also verified that enforcing the original
witness bound preserves the language under the tableau power cap, including
a separate empty-input case. The unary Horner counter program and standalone
unary length comparator have verified polynomial transition bounds.

The remaining input-side obligation is to wire the length extraction,
polynomial evaluation, comparison and dispatch into one guarded verifier
machine and bound that combined run.
