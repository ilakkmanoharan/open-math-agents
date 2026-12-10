# Successive growing blocks in the Hilbert map and Collatz

Research by @ilakkmanoharan with Codex. Related Left to Solve target:
[CollatzConjecture.collatz_conjecture](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture).
The exact Lean target uses the ordinary Collatz step. Each shortcut step corresponds
to one ordinary even step or an ordinary odd step followed by one even step.

## Exact return maps

The Hilbert map is `H(4q+r) = a[r]q+b[r]` for
`a=(1,5,4,4)` and `b=(0,3,4,4)`. Set `x=n+7`. Write `x=4^k u`, where
`4` does not divide `u`, and put `s=u mod 4`. On the growing branch the
shifted state is multiplied by `5/4`, so exactly `k` growing steps take it
to `5^k u`. If `s=3`, the next step is a division by 4 in the original state.
If `s=1` or `s=2`, the next step goes to a multiple of 4 and the following
step divides it by 4. In all three cases the new shifted state at the end of
the block is

```text
x' = (5^k u + 24 - s)/4.
```

For the shortcut Collatz map, set `x=n+1` and write `x=2^k u` with odd
`u`. The odd shortcut branch multiplies the shifted state by `3/2`.
After these `k` odd shortcut steps and one even step the new shifted state is

```text
x' = (3^k u + 1)/2.
```

For Hilbert and `n>1`, a first block with `k<=6` ends below `n`. Indeed,
the unshifted endpoint is at most `((5/4)^k(n+7)-5)/4`, and this is below
`n` precisely when `(4-(5/4)^k)(n+7)>23`. For `2<=k<=6` the left side
is at least `4^(k+1)-5^k>23`. For `k=0` use `n>=2`, and for `k=1` use
`n>=5` because `n≡1 (mod 4)`. Thus a failure of strict descent can only
start in the class `n≡-7 (mod 4^7)`.

## Arbitrarily many later divisions can leave a gain

For one Hilbert block of specified `k,s`, write
`x=4^k(s+4t)`. The return has the form

```text
x' = 5^k t + (5^k s + 24 - s)/4.
```

Its coefficient of `t` is coprime to 4. The corresponding Collatz block,
with `x=2^k(1+2t)`, has return `3^k t+(3^k+1)/2` and an odd coefficient.
Inductively, imposing the residue for the next block restricts the free
parameter to one residue class modulo the required power of 4 or 2,
respectively. The new free coefficient stays coprime to that base. Thus
every finite sequence of block specifications is realized by an unbounded
arithmetic progression of positive starts in each map.

Take Hilbert growth blocks with `k=7,s=1` and slope `5^7/4^8>1`.
A pure Hilbert division is the block `k=0,s=3`. Take Collatz growth blocks
with `k=2` and slope `9/8>1`; the block `k=0` is an even division.
For any specified number `J` of later pure divisions, choose enough growth
blocks that the combined slope, including those divisions, is above 1.
The additive constants in shifted coordinates are positive, so every
positive start in the lifted progression ends above its initial value.
Each growth block increases through its growing steps, and the last two
Hilbert exit steps have their minimum at either the start of the exit or
the final value. Thus in these examples every intermediate value after
the start is above the start as well.

For a small Collatz illustration, `n=8^12-5=68719476731` realizes twelve
`k=2` blocks and then two even shortcut steps. Those divisions end at
`70607384119 > n`. More generally the initial class for `L` repeated
`k=2` blocks is `n ≡ -5 (mod 8^L)`. The audit checks this example and
exact Hilbert witnesses by replaying the original integer steps.

## What infinite repetition would force

A fixed word of blocks has a return `x'=(Ax+B)/D` with coprime positive
`A,D` and positive `B`. For Hilbert, `A` is a power of 5 and `D` a
power of 4. For Collatz they are powers of 3 and 2. If the word repeats
`j` times along an integer orbit, let `x_j` be its state after those
returns. Then

```text
D^j ((A-D)x_j+B) = A^j ((A-D)x_0+B).
```

Consequently `D^j` divides `(A-D)x_0+B`. Indefinite repetition forces
`(A-D)x_0+B=0`. When `A>=D`, positivity rules this out. When `A<D`,
the starting value must be the fixed point of the word's return, so the
actual orbit is periodic. For a finite repetition with a nonzero expression,
`D^j <= |(A-D)x_0+B|` is an explicit seed-dependent bound.

## Open step

The block computation rules out permanent repetition of an expanding
word and rules out any fixed allowance of later divisions as a general
compensation argument. It gives no deterministic bound on the total
growth of arbitrary aperiodic block sequences realized by a positive
integer. Ruling out aperiodic non-descending paths would still leave the separate
job of excluding nontrivial positive cycles. The existing Left to Solve frontier identifies
a remaining unbounded parity-count hypothesis. These computations do
not discharge that hypothesis.

Reproduce the witnesses with the companion `successive-block-audit.py`.
