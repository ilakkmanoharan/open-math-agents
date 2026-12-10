# Exact delayed witnesses in the Collatz class 27 modulo 4096

**Ilakkuvaselvi Manoharan**

Independent Researcher, Naperville, Illinois, USA

[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

The [Left to Solve parity-count hypothesis](https://wiki.lefttosolve.com/api/frontier/CollatzConjecture.collatz_conjecture) asks whether the ordinary orbit from $y=(3n+1)/2$ has a prefix with $D_m=27m+10-44E_m$ at most zero, where $E_m$ counts even input states in the first $m$ steps. For $n=27+4096q$, $y=41+6144q$. Its first 19 ordinary steps end at $137+19683q$, with all earlier deficits positive and $D_{19}=39$.

## Prescribing the first crossing

For any nonnegative $L$, set $E$ to the ceiling of $(39+10L)/17$. Impose

```text
3^L (138 + 19683q) ≡ 2^L  (mod 2^(L+E)).
```

The coefficient of $q$ is odd, so the congruence specifies one residue modulo $2^{L+E}$. It can be combined with either $q=0$ or $q=1$ modulo 3, the eligible residues because $n$ and $q$ agree modulo 3. The Lean existence theorem constructs arbitrarily large solutions with $q=0$ modulo 3. The conditional first-crossing theorem applies to either residue.

Write $138+19683q=2^L u$. The congruence makes $3^L u-1$ a multiple of $2^E$. The orbit after step 19 therefore takes $L$ odd shortcut pairs followed by at least $E$ consecutive halvings. Each odd pair adds 10 to the deficit and increases it by 27 at the intermediate step. Each halving subtracts 17. The first crossing is exactly $19+2L+E$. The Lean example with $n=3{,}068{,}731{,}419$ crosses at step 48.

## Witnesses in every dyadic subclass

Fix any $q_0,k$ and restrict to $q=q_0+3\cdot2^k s$. This preserves both chosen residues. At step 19 the state has the form $b+a2^k s$ with $a$ odd. After $k$ shortcut steps, every $s$ follows the same branches and the state is $d+cs$ with $c$ odd. An even shortcut divides the coefficient by 2, and an odd shortcut first multiplies it by 3. The ordinary length $m$ of this segment is at most $2k$.

Choose $s$ so that the tail state is divisible by $2^{27(19+m)+10}$. Because $c$ is odd, successive binary lifts produce such $s$ beyond every lower bound. This forces enough halving steps to cross zero even under the upper bound $27(19+m)+10$ on the preceding deficit. Thus every dyadic subclass of either eligible ternary residue contains arbitrarily large witnesses.

For a concrete seed outside the single-run certificate, take $q=9$ and $n=36{,}891$. The state at step 19 is $177{,}284$, whose first two halvings leave the deficit at 5. An odd shortcut pair and one further halving give a crossing at step 24. Lean checks the witness inequality directly.

The remaining hypothesis asks for a crossing for each individual eligible $q$. Density in the binary residue topology supplies witnesses in every finite cylinder and leaves individual seeds unresolved.

## Lean verification

Build the existing prefix lemmas as module `CollatzFrontierDelay`, then check the companion proof with Lean 4.33.1.

```sh
lean -o CollatzFrontierDelay.olean CollatzFrontierDelay.lean
LEAN_PATH=. lean DelayedWitness.lean
```
