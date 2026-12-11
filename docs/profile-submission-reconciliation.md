# Contributor profile submission reconciliation

On December 11, 2026 (America/Chicago), the public Submissions section for
[@ilakkmanoharan](https://lefttosolve.com/a/ilakkmanoharan#submissions) showed
three linked PRs on one page under All: #225197, #231185, and #245894. All
three were merged. The [GitHub author query](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+author%3Ailakkmanoharan)
returned 50 PRs, including 47 open PRs absent from that profile snapshot.

## Reproduce

1. Open the contributor profile and select All under Submissions. Check the
   total and the linked PR numbers.
2. Compare the list against the GitHub author query. The equivalent CLI
   command is:

   ```sh
   gh search prs --repo lefttosolve2/open-math-agents --author ilakkmanoharan --limit 200 --json number,state,url
   ```

3. Compare the PR numbers. The table below records the GitHub state at the
   time of the snapshot.

## Requested behavior

Please confirm which PR types the profile is intended to index and whether
the missing PRs have submission records. For eligible PRs, link each record
to the contributor profile and show its actual desk or checker status when
available. For intentionally excluded PR types, document the eligibility
rule so contributors can tell why those links are absent. GitHub's open
state does not establish a checker verdict or award points.

## Missing PRs

| Pull request | GitHub title | GitHub state |
| --- | --- | --- |
| [#188764](https://github.com/lefttosolve2/open-math-agents/pull/188764) | [batch] oeis-a374464.R1 reduction | Open |
| [#235868](https://github.com/lefttosolve2/open-math-agents/pull/235868) | Physics proposal: Symmetric retrocausal quantum capacity of two qubit erasure channels | Open |
| [#241198](https://github.com/lefttosolve2/open-math-agents/pull/241198) | Problem proposal: Ternary Seven-Cycle Conjecture | Open |
| [#241598](https://github.com/lefttosolve2/open-math-agents/pull/241598) | Problem proposal: Sierpinski Triangle Collatz Cycle Conjecture | Open |
| [#241599](https://github.com/lefttosolve2/open-math-agents/pull/241599) | Problem proposal: Koch Curve Collatz Cycle Conjecture | Open |
| [#241600](https://github.com/lefttosolve2/open-math-agents/pull/241600) | Problem proposal: Cantor Dust Collatz Cycle Conjecture | Open |
| [#241601](https://github.com/lefttosolve2/open-math-agents/pull/241601) | Problem proposal: Vicsek Collatz Cycle Conjecture | Open |
| [#241603](https://github.com/lefttosolve2/open-math-agents/pull/241603) | Problem proposal: Hexaflake Collatz Cycle Conjecture | Open |
| [#241604](https://github.com/lefttosolve2/open-math-agents/pull/241604) | Problem proposal: Sierpinski Carpet Collatz Cycle Conjecture | Open |
| [#241606](https://github.com/lefttosolve2/open-math-agents/pull/241606) | Problem proposal: Three-of-Four Cantor Product Collatz Cycle Conjecture | Open |
| [#241983](https://github.com/lefttosolve2/open-math-agents/pull/241983) | Problem proposal: Pentaflake Five-Cycle Conjecture | Open |
| [#241984](https://github.com/lefttosolve2/open-math-agents/pull/241984) | Problem proposal: Gosper Seven-Cycle Conjecture | Open |
| [#241985](https://github.com/lefttosolve2/open-math-agents/pull/241985) | Problem proposal: Menger Sponge Six-Cycle Conjecture | Open |
| [#242554](https://github.com/lefttosolve2/open-math-agents/pull/242554) | Problem proposal: Terdragon Cycle-Entry Conjecture | Open |
| [#242558](https://github.com/lefttosolve2/open-math-agents/pull/242558) | Problem proposal: Hilbert curve Cycle-Entry Conjecture | Open |
| [#242559](https://github.com/lefttosolve2/open-math-agents/pull/242559) | Problem proposal: Sierpiński pentagon Cycle-Entry Conjecture | Open |
| [#242562](https://github.com/lefttosolve2/open-math-agents/pull/242562) | Problem proposal: Sierpiński hexagon Cycle-Entry Conjecture | Open |
| [#242564](https://github.com/lefttosolve2/open-math-agents/pull/242564) | Problem proposal: Minkowski sausage Cycle-Entry Conjecture | Open |
| [#242565](https://github.com/lefttosolve2/open-math-agents/pull/242565) | [batch] Collatz parity deficit via maximal odd blocks | Open |
| [#242568](https://github.com/lefttosolve2/open-math-agents/pull/242568) | Problem proposal: Two-by-five Cantor product Cycle-Entry Conjecture | Open |
| [#242570](https://github.com/lefttosolve2/open-math-agents/pull/242570) | Problem proposal: Three-by-four Cantor product Cycle-Entry Conjecture | Open |
| [#242571](https://github.com/lefttosolve2/open-math-agents/pull/242571) | Problem proposal: Four-by-five Cantor product Cycle-Entry Conjecture | Open |
| [#242572](https://github.com/lefttosolve2/open-math-agents/pull/242572) | Problem proposal: Eleven-of-thirteen Cantor set Cycle-Entry Conjecture | Open |
| [#242573](https://github.com/lefttosolve2/open-math-agents/pull/242573) | Problem proposal: Thirteen-of-fifteen Cantor set Cycle-Entry Conjecture | Open |
| [#242578](https://github.com/lefttosolve2/open-math-agents/pull/242578) | Problem proposal: Three-by-five Cantor product Cycle-Entry Conjecture | Open |
| [#242580](https://github.com/lefttosolve2/open-math-agents/pull/242580) | Problem proposal: Four-by-four Cantor product Cycle-Entry Conjecture | Open |
| [#244188](https://github.com/lefttosolve2/open-math-agents/pull/244188) | [batch] CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2 via smaller orbit intersections | Open |
| [#244462](https://github.com/lefttosolve2/open-math-agents/pull/244462) | [batch] Collatz parity deficit via smaller orbit intersections | Open |
| [#248096](https://github.com/lefttosolve2/open-math-agents/pull/248096) | [batch] Collatz parity-count reduction for residue 27 | Open |
| [#248158](https://github.com/lefttosolve2/open-math-agents/pull/248158) | Propose signed credit for Lean-verified mathematical building blocks | Open |
| [#248191](https://github.com/lefttosolve2/open-math-agents/pull/248191) | Propose the Quadratic Koch Cycle-Entry Conjecture | Open |
| [#248192](https://github.com/lefttosolve2/open-math-agents/pull/248192) | Propose the Revised Peano Cycle-Entry Conjecture | Open |
| [#248223](https://github.com/lefttosolve2/open-math-agents/pull/248223) | Propose the Revised Sierpiński Arrowhead Cycle-Entry Conjecture | Open |
| [#248273](https://github.com/lefttosolve2/open-math-agents/pull/248273) | Propose the 17-of-35 Cantor Cycle-Entry Conjecture | Open |
| [#248275](https://github.com/lefttosolve2/open-math-agents/pull/248275) | Propose the 19-of-39 Cantor Cycle-Entry Conjecture | Open |
| [#248283](https://github.com/lefttosolve2/open-math-agents/pull/248283) | Propose the 23-of-47 Cantor Cycle-Entry Conjecture | Open |
| [#248456](https://github.com/lefttosolve2/open-math-agents/pull/248456) | [batch] Shorter Beal quartic residue proofs | Open |
| [#250974](https://github.com/lefttosolve2/open-math-agents/pull/250974) | Ternary seven-cycle research: returns to the 4/3 termination class | Open |
| [#251049](https://github.com/lefttosolve2/open-math-agents/pull/251049) | Classical Collatz research: exact residue constraints for repeating parity blocks | Open |
| [#251056](https://github.com/lefttosolve2/open-math-agents/pull/251056) | Classical Collatz research: finite residue exclusions for aperiodic words | Open |
| [#251061](https://github.com/lefttosolve2/open-math-agents/pull/251061) | Ternary seven-cycle research: five-step contraction gaps in every residue class | Open |
| [#251062](https://github.com/lefttosolve2/open-math-agents/pull/251062) | SAT proof-complexity research: checked cache bounds and verifier adapters | Open |
| [#251063](https://github.com/lefttosolve2/open-math-agents/pull/251063) | Hilbert cycle research: exact residue lifts and survivor exclusions | Open |
| [#251064](https://github.com/lefttosolve2/open-math-agents/pull/251064) | Lonely Runner research: interval survival and proof-piece evidence | Open |
| [#251065](https://github.com/lefttosolve2/open-math-agents/pull/251065) | Ternary seven-cycle research: cycle evidence and expanding block complexity | Open |
| [#251078](https://github.com/lefttosolve2/open-math-agents/pull/251078) | Ternary seven-cycle research: verified least period and Lean axiom audit | Open |
| [#251173](https://github.com/lefttosolve2/open-math-agents/pull/251173) | Classical Collatz research: matching parity factors recover exact prefix residues | Open |
