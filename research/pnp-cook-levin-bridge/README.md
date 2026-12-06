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
clauses with a polynomial-time machine. The verifier adapter is now discharged by the result below.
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

The integrated `TaggedWitnessGate.dispatchWithinPolynomial` now checks
length extraction, polynomial evaluation, length comparison and dispatch
as a single finite TM2 prefix. Its bound is polynomial in the actual
tagged input length. An overlong witness goes to the rejection
continuation, and the exact recoded input remains on a reversed buffer.

### End-to-end verifier transport

`CommandVerifier.verifierTransport` now discharges the verifier adapter
in the pinned Lean model. The composed TM2 machine clears scratch and
returns canonical false on an overlong witness before the original verifier
runs. In-bound nonempty pairs reach the original verifier with the exact
recoded payload. For empty input, the compiled language bit is used only
with the empty witness.

Lean 4.33.1 checked `equalityFromGuardedTableau` using that transport.
The remaining Cook–Levin adaptation is the polynomial-time dense-to-3-SAT
output conversion. The equality theorem also assumes a polynomial-time
3-SAT decider.
