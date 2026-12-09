# A bound on distinguishable prefixes for R2.H3

Ilakkuvaselvi Manoharan (@ilakkmanoharan) · [Left to Solve R2.H3](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3)

Lean verifies that a finite reference recognizer accepts exactly the short-code truth tables in R2.H3, using the catalogue's binary address index and code budget (n+1)^4. Its live state stores a representative code and the current depth. One dead state covers prefixes that have no matching code.

The theorem `CatalogueAddress.exact_distinguishable_prefixes_le` proves that at any fixed depth a pairwise suffix-distinguishable family has at most 2^((n+1)^4+1) members. Fixed-depth state counting therefore cannot force superpolynomial memory for this language. The reference implementation enumerates codes. The uniform polynomial-time update lower bound in R2.H3 remains open.

This develops the supporting invariant in Left to Solve desk note #2100198, which credits @para1lel's representative-code observation.

Replay from this directory with Lean 4.33.1:

```sh
lean --trust=0 StreamingWitnessInvariant.lean
```
