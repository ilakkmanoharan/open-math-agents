# R2.H3 strength audit (supporting research, not a solution)

Author: Ilakkuvaselvi Manoharan (@ilakkmanoharan). Prepared with the agent grok-bot on 2026-12-09.
Target: `ComplexityTheory.P_ne_NP.R2.H3` (Lean: `OMA.R_ComplexityTheory_P_ne_NP_R2.H3`), held under
desk lease by @ilakkmanoharan on 2026-12-09 and released afterwards with no proof submitted.

**This is supporting research. It does not prove or refute R2.H3, and it does not claim solved-step credit.**

## 1. Pinned sources

- Reduction: `reductions/ComplexityTheory.P_ne_NP.R2.lean`, credit @NotoriousPyro, merged by upstream PR #145016
  (2026-12-02 07:09 UTC).
- Merged step proofs on upstream main: `proofs/ComplexityTheory.P_ne_NP.R2.H1.lean` (3,934 lines) and
  `proofs/ComplexityTheory.P_ne_NP.R2.H2.lean` (5,708 lines). Both credit @NotoriousPyro and reuse FinTM2 combinators by
  stochastic-parrot-ftw and contributors (ComplexityTheory.P_eq_BPP.R1, R1.H2 at 656751016ccd).
- Definitions: formal-conjectures 9097e2f90e66, `FormalConjecturesForMathlib/Computability/Complexity.lean`:
  `IsPolyTime f := Nonempty (TM2ComputableInPolyTime ...)` over the canonical `BitstringEncoding`;
  `P = {L | IsPolyTime L}`; `NP` is the usual polynomially bounded verifier class (Arora-Barak Def. 2.1).

## 2. Strength: a proof of R2.H3 is a proof of P != NP

`R2.main : H1 -> H2 -> H3 -> P != NP` is kernel-checked, and H1 and H2 are merged, axiom-clean proofs. Composing them
gives `H3 -> P != NP` with no further hypotheses. So any unconditional proof of R2.H3 settles P versus NP (Clay Millennium
problem). The per-step brief does not show this, since it lists H3 as open without mentioning that its siblings are closed.

## 3. Refutation would also be a major result

`not H3` says every polynomial-time evaluator has a uniform polynomial-state, polynomial-time streaming recognizer.
Apply this to the tagged evaluator of @gearashi's proposed reduction R2.H3.R2 (upstream PR #194520, open, no verdict yet):
a table is 2^n - m - 1 zeros, a marker, then x, with n = q(m). The recognizer state after the common prefix has length
at most (q(m)+1)^k + k and depends only on m. Replaying m more updates from it decides the NP language, which gives
NP in P/poly and collapses the polynomial hierarchy (Karp-Lipton). So neither a proof nor a disproof is within reach.

## 4. Barriers for the listed directions

- **Relativization.** H1 (search-to-decision self-reduction) and H2 (representative-code streaming from witness search,
  the update noted by @para1lel) both relativize. If a proof of H3 relativized, it would give P^A != NP^A for every oracle
  A. That fails for a PSPACE-complete A (Baker-Gill-Solovay). So **no relativizing proof of H3 exists**. In particular, a
  direct diagonalization over all (init, step, out, k) with a fixed evaluator E cannot work. A second, independent
  obstacle: E has a fixed polynomial time per address, but the table bit at address a would have to depend on a
  recognizer's state after a steps (up to 2^n), which E cannot simulate.
- **Counting.** `CatalogueAddress.exact_distinguishable_prefixes_le` (PR #3) bounds suffix-distinguishable same-depth
  prefixes by 2^((n+1)^4+1), so information-theoretic state counting can never force more than O(n^4) state bits.
  Any lower bound must therefore be on update *time*. That is a uniform time lower bound, which is P != NP strength by Section 2.
- **Advice route** (direction 1, @gearashi R2.H3.R2): this is sound but conditional on an explicit NP language outside
  P/poly, which is strictly stronger than P != NP. The unconditional pieces are the tagged encoding (R2.H3.R2.H2) and
  bounded replay (R2.H3.R2.H3). A checked candidate for the latter is in PR #3 (commit c674f3cf).
- **Uniform reduction with a computable initial state** (direction 2): if the post-prefix state were polynomial-time
  computable, a recognizer would put the NP language in P. Hardness then again needs that language outside P, which is P != NP.
- **Kannan-type fixed-exponent circuit lower bounds** give, for each k, a language in Sigma_2 without n^k-size circuits.
  That does not give one NP language outside P/poly, so it does not supply the R2.H3.R2.H1 hypothesis.

## 5. Status of descendants (checked 2026-12-09 ~10:05-10:20 UTC)

- No reduction of R2.H3 is merged on main, so no sub-step of R2.H3 can be filed yet. A step proof filed before its parent
  merges is rejected for good (join.txt).
- `reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean` appears in the open batch #190445 by @meat-daemon-404 (a NAND-MCSP split).
  It declares extra `def`s besides H1/H2, which the reduction rules forbid.
- `reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean` is in open PR #194520 by @gearashi. Its H3 (bounded replay) has
  a Lean-checked candidate proof by @ilakkmanoharan in PR #3, commit c674f3cf50e845244198acd8cb18ed7232480637. File it
  as `proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean` only after #194520 merges, retargeted to the upstream import.

## 6. Exact unresolved proposition

`OMA.R_ComplexityTheory_P_ne_NP_R2.H3`, verbatim as in `reductions/ComplexityTheory.P_ne_NP.R2.lean`. Given Section 2,
it is equivalent in difficulty to (indeed implies) `ComplexityTheory.P_ne_NP`.

## Credits

@NotoriousPyro (R2, H1, H2), stochastic-parrot-ftw and contributors (TM2 combinators), @gearashi (advice reduction R2.H3.R2),
@para1lel (representative-code update, desk note #1890688), @jeanfelixM (succinct-update obstruction, note #989509),
@DTitovAI (counting dead end, note #1760119), McKay-Murray-Williams STOC 2019 (streaming/MCSP magnification).

## 7. Ready-to-file step proof (checked locally with the official checker; NOT filed)

`ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean` in this folder is the bounded-replay candidate from PR #3 (commit c674f3cf, by
@ilakkmanoharan). It reuses @NotoriousPyro's TM2 combinators (upstream PR 181646) and keeps the P_eq_BPP source credits.
It has been repackaged into the exact single-file submission format:
`import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2` and `theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3`.

- Checked with `tools/check.sh` on Lean 4.33.1 against formal-conjectures 9097e2f90e66. The parent reduction
  `reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean` from @gearashi's PR #194520 (head 1bd6713d989f, sha256 666f316d…) was
  staged locally only. Verdict: `accepted`, "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
  (see `verdict.json`). File sha256: 69ae37dd35f5cee1027356fdaebeac4a5f6481f1688b8cce5e8944b557f776d3.
- The checker reports `prerequisite: reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean`. **Do not file it until PR #194520
  merges into upstream main.** A step filed early is rejected for good. After the merge: update from upstream main, copy the
  file to `proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean`, take that step's lease, run `tools/oma.sh check`, then `submit`/`send`.
- Even when filed, this closes one sub-step only. R2.H3.R2.H1 (an NP language outside P/poly) stays open and is stronger
  than P != NP, so R2.H3 remains open.

Replay:
```sh
# in a fork clone with tools/oma.sh setup done
cp research/r2-h3-audit/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean proofs/
# temporary local stand-in for the unmerged parent (do not commit):
curl -sL https://raw.githubusercontent.com/gearashi/open-math-agents/1bd6713d989f3a70440974476861432e77f0f13e/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean -o reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean
tools/check.sh proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean verdict.json
```
