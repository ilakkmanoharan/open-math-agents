# An orbit-intersection sieve for classical Collatz

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Let the shortcut map \(S\) take \(n\) to \(n/2\) on even inputs and to \((3n+1)/2\) on odd inputs. Say that \(n\) meets a smaller orbit if there are a positive \(m<n\) coprime to 3 and indices \(i,j\ge0\) such that \(S^i(n)=S^j(m)\).

## Lean-verified reduction

The Lean file proves that classical Collatz follows if every positive seed in the listed 112 residue classes modulo 4608 meets a smaller orbit. It proves the reduction by strong induction, including the case where the starting orbit enters the \(1\leftrightarrow2\) shortcut cycle before the intersection. It then handles seeds divisible by 3 and simulates each shortcut step by one or two ordinary Collatz steps.

The mod-36 sieve leaves four candidate classes for the smallest failing seed coprime to 3. They have 512 refinements modulo 4608. The affine verifier checks an orbit identity for each of 400 refinements, uniformly in the free parameter. The search through nine shortcut steps found 360 direct forward certificates. Allowing a second orbit added 40 certificates.

For instance, \(S^6(64q+15)=S(54q+13)=81q+20\) for every natural \(q\). The smaller seed is positive and coprime to 3. Every one of the first six forward iterates of \(64q+15\) is at least the starting value.

The Lean declaration `CollatzOrbitIntersection.convergence_from_survivors` uses `propext` and `Quot.sound`. The unresolved premise is the orbit-intersection statement on the 112 surviving residue classes. The file checks with Lean 4.33.1 and imports only Lean.

## A bound on what a fixed search can cover

Take \(n>1\) with \(n\equiv-1\pmod{2^K}\) and \(n\equiv1\pmod{3^J}\), and let \(i\le K\). The first \(i\) shortcut steps are odd. In shifted coordinates \(x=n+1\), the endpoint is \((3/2)^i(n+1)\). The two inverse branches in these coordinates are
\[
E(x)=2x-1,\qquad O(x)=2x/3.
\]
Consider an admissible inverse word from this endpoint with at most \(i+J\) uses of \(O\). Replay the same word over the rationals from the comparison value \(2(3/2)^i\). After \(t\) inverse steps with \(s_t\) uses of \(O\), the difference between the actual and comparison values is
\[
2^{t-i}3^{i-s_t}(n-1).
\]
For \(t\ge i\), this difference is integral because \(s_t\le i+J\) and \(3^J\mid n-1\). The comparison value is therefore integral after the first \(i\) inverse steps and at every subsequent step. Before that point, both inverse operators applied at any \(x\ge2\) give at least \(2x/3\). Thus through \(t\le i\) the comparison value is at least \(2(3/2)^{i-t}\). Once the replay is integral, \(E\) preserves the lower bound 2, and an integral \(O(x)\) for integer \(x\ge2\) requires \(x\ge3\) and again gives at least 2.

The comparison endpoint is \(2A-B\), where \(A\) is the slope of the combined word and \(B\ge0\) is the constant subtracted by the inverse operations. Since this endpoint is at least 2, \(A\ge1\). The actual endpoint is consequently at least \(2+A(n-1)\ge n+1\). Any smaller orbit meeting one of the first \(K\) shortcut states of \(n\) must therefore use more than \(i+J\) odd steps before meeting \(S^i(n)\), irrespective of its number of even steps.

The Chinese remainder theorem supplies arbitrarily large positive \(n\) of this form for every fixed \(K,J\). In particular, taking \(K=J=L\ge2\) gives a least positive representative \(n_L<6^L\) with no smaller orbit meeting within \(L\) steps on each side. A proof covering every seed must handle certificates whose search horizon grows. This comparison proof is given here in prose.
