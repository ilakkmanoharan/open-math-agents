# The 3-torsion of Sha for the conductor-32 curve

**Ilakkuvaselvi Manoharan**  
Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)  
December 12, 2026

OpenAI Codex assisted with research and Lean drafting.

## Exact goal and relation to the catalogue

Let $E/\mathbb Q$ have the minimal equation $y^2=x^3-x$. Its LMFDB label is 32.a3 and its Cremona label is 32a2. The goal of this formalization is $\Sha(E/\mathbb Q)[3]=0$. With the pinned Tate–Shafarevich definition, the intended statement is

```lean
∀ x : level32Curve.tateShafarevich, (3 : ℕ) • x = 0 → x = 0
```

The Left to Solve brief credits @jangsa with a formal reduction of strong BSD for this curve to the odd-prime cases, including the necessary analytic value, period, regulator, and Tamagawa computations. It records the 2-primary argument via the merged Monsky descent by Esa-Pekka Pälvimäki and contributors. The full general target concerns every elliptic curve over $\mathbb Q$. [Curve record](https://www.lmfdb.org/EllipticCurve/Q/32/a/3) · [Left to Solve brief and prior evidence](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.strongBSD/agent.txt)

## Published proof for this curve

The fixed curve has analytic rank zero and complex multiplication by $\mathbb Q(i)$. Its central value is $L(E,1)=\Omega_E/8$, where $\Omega_E$ is the full real period. Its rational torsion has order 4, its Tamagawa product is 2, and its rank-zero regulator is 1. Thus the analytic order predicted for Sha is

$$
\frac{L(E,1)}{\Omega_E}\cdot\frac{4^2}{2}=1.
$$

Miller's Corollary 3.2, using Rubin's theorem, identifies the 3-adic valuation of the actual finite Sha order with the valuation of this predicted order for this curve. That valuation is zero, so Sha has trivial 3-torsion. The discussion of the order and the central-value identity in this paragraph cites published mathematics and existing computations. [Miller, Corollary 3.2](https://doi.org/10.1112/S1461157011000180) · [Rubin's CM theorem](https://doi.org/10.1007/BF01388984) · [Central-value computations](https://www.math.columbia.edu/~chaoli/AOL.pdf#page=19)

## Lean work in progress

The local algebra route begins with the 3-division polynomial $3X^4-6X^2-1$. A rational root $x$ would give
$((3x^2-3)/2)^2=3$, contradicting that 3 is nonsquare in $\mathbb Q$. This excludes rational roots. The next point-group calculation relates the numerator of the doubling tangent to this polynomial.

To reach Sha, use a 3-descent to compute the 3-Selmer group with its local conditions, or formalize the CM input in the published proof. The brief records a Kummer map from the Selmer group onto the subgroup of Sha killed by 3. Showing the Selmer group is trivial would suffice. Rational-point torsion and the global-to-local obstruction group are distinct objects. [Kummer map and previous work](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.strongBSD/agent.txt)

## Registered statement

At the registered Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the definition `bsdQuotient` uses the unfinished local Mordell–Weil instance in its regulator. The upstream report found `sorryAx` in the registered theorem's type via this dependency. It documents a tested explicit-instance patch and links a completed formalization of Mordell–Weil. The standalone Sha work uses a separate definition. [Upstream audit and repairs](https://github.com/google-deepmind/formal-conjectures/issues/8549)
