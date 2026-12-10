import CollatzFrontierDelay

namespace CollatzFrontierDelay

theorem iterate_add (x a b : Nat) :
    iterate (a + b) x = iterate b (iterate a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, iterate, iterate, ih]

theorem evenCount_add (x a b : Nat) :
    evenCount (a + b) x = evenCount a x + evenCount b (iterate a x) := by
  induction b with
  | zero => simp [evenCount]
  | succ b ih =>
    rw [Nat.add_succ, evenCount, evenCount, ih, iterate_add]
    omega

theorem oddPair (x : Nat) (h : x % 2 = 1) :
    iterate 2 x + 1 = 3 * (x + 1) / 2 ∧ evenCount 2 x = 1 := by
  simp only [iterate, ordinary, evenCount]
  simp [show x % 2 ≠ 0 by omega, show (3 * x + 1) % 2 = 0 by omega]
  omega

theorem oddRun (j x u : Nat) (hx : x + 1 = 2 ^ j * u) :
    iterate (2 * j) x + 1 = 3 ^ j * u ∧ evenCount (2 * j) x = j := by
  induction j generalizing x u with
  | zero => simpa [iterate, evenCount] using hx
  | succ j ih =>
    have hx' : x + 1 = 2 * (2 ^ j * u) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] using hx
    have ho : x % 2 = 1 := by omega
    obtain ⟨hs, hc⟩ := oddPair x ho
    have hn : iterate 2 x + 1 = 2 ^ j * (3 * u) := by
      rw [hs, hx', show 2 ^ j * (3 * u) = 3 * (2 ^ j * u) by ac_rfl]
      omega
    obtain ⟨ht, he⟩ := ih (iterate 2 x) (3 * u) hn
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, iterate_add, evenCount_add, ht, hc, he]
    constructor
    · rw [Nat.pow_succ, Nat.mul_assoc]
    · omega

theorem evenRun (j u : Nat) :
    iterate j (2 ^ j * u) = u ∧ evenCount j (2 ^ j * u) = j := by
  induction j with
  | zero => simp [iterate, evenCount]
  | succ j ih =>
    have hx : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [Nat.pow_succ]; ac_rfl
    have hs : iterate 1 (2 ^ (j + 1) * u) = 2 ^ j * u := by
      rw [hx]
      simp [iterate, ordinary]
    have hc : evenCount 1 (2 ^ (j + 1) * u) = 1 := by
      rw [hx]
      simp [evenCount, iterate]
    let z := 2 ^ (j + 1) * u
    change iterate (j + 1) z = u ∧ evenCount (j + 1) z = j + 1
    rw [show j + 1 = 1 + j by omega, iterate_add, evenCount_add, hs, hc, ih.1, ih.2]
    omega

def firstCrossing (x m : Nat) : Prop :=
  27 * m + 10 ≤ 44 * evenCount m x ∧
    ∀ t < m, 44 * evenCount t x < 27 * t + 10

theorem exactCrossing (q L E u v : Nat)
    (hodd : 138 + 19683 * q = 2 ^ L * u)
    (heven : 3 ^ L * u = 2 ^ E * v + 1)
    (hlo : 17 * E < 39 + 10 * L + 17)
    (hhi : 39 + 10 * L ≤ 17 * E) :
    firstCrossing (41 + 6144 * q) (19 + 2 * L + E) := by
  let y := 41 + 6144 * q
  let x := 137 + 19683 * q
  have hy : y = 2048 * (3 * q) + 41 := by dsimp [y]; omega
  have hprefix : iterate 19 y = x := by rw [hy, state19]; dsimp [x]; omega
  have hcount : evenCount 19 y = 11 := by rw [hy, count19]
  have hx : x + 1 = 2 ^ L * u := by dsimp [x]; omega
  obtain ⟨hs, hc⟩ := oddRun L x u hx
  have hz : iterate (2 * L) x = 2 ^ E * v := by omega
  have hb : evenCount (19 + 2 * L) y = 11 + L := by
    rw [evenCount_add, hprefix, hcount, hc]
  have ht : iterate (19 + 2 * L) y = 2 ^ E * v := by
    rw [iterate_add, hprefix, hz]
  change firstCrossing y _
  constructor
  · rw [evenCount_add, hb, ht, (evenRun E v).2]
    omega
  · intro t htm
    by_cases h19 : t < 19
    · rw [hy]
      exact allEarlyDeficitsPositive _ _ (by omega)
    by_cases hrun : t < 19 + 2 * L
    · let j := (t - 19) / 2
      have hj : j ≤ L := by dsimp [j]; omega
      have hpow : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by
        rw [← Nat.pow_add, show j + (L - j) = L by omega]
      have hjx : x + 1 = 2 ^ j * (2 ^ (L - j) * u) := by
        rw [hx, hpow, Nat.mul_assoc]
      have hbefore : evenCount (19 + 2 * j) y = 11 + j := by
        rw [evenCount_add, hprefix, hcount, (oddRun j x _ hjx).2]
      have hcases : t = 19 + 2 * j ∨ t = (19 + 2 * j) + 1 := by dsimp [j]; omega
      rcases hcases with ht' | ht'
      · rw [ht', hbefore]
        omega
      · rw [ht', evenCount, hbefore]
        split <;> omega
    · let k := t - (19 + 2 * L)
      have hk : k < E := by dsimp [k]; omega
      have hpow : 2 ^ E = 2 ^ k * 2 ^ (E - k) := by
        rw [← Nat.pow_add, show k + (E - k) = E by omega]
      have hpartial : evenCount ((19 + 2 * L) + k) y = 11 + L + k := by
        rw [evenCount_add, hb, ht, hpow, Nat.mul_assoc, (evenRun k _).2]
      have hindex : t = (19 + 2 * L) + k := by dsimp [k]; omega
      rw [hindex, hpartial]
      omega

-- An odd affine coefficient permits lifting a zero residue one bit at a time.
theorem affineZero (a b k : Nat) (ha : a % 2 = 1) :
    ∃ t v : Nat, a * t + b = 2 ^ k * v := by
  induction k generalizing b with
  | zero => exact ⟨0, b, by simp⟩
  | succ k ih =>
    let e := b % 2
    have he : e = 0 ∨ e = 1 := by dsimp [e]; omega
    have hpar : (a * e + b) % 2 = 0 := by
      rcases he with h | h <;> simp [h] <;> omega
    obtain ⟨t, v, hv⟩ := ih ((a * e + b) / 2)
    refine ⟨2 * t + e, v, ?_⟩
    rw [Nat.mul_add, show a * (2 * t) = 2 * (a * t) by ac_rfl,
      Nat.pow_succ, show (2 ^ k * 2) * v = 2 * (2 ^ k * v) by ac_rfl]
    omega

private theorem pow3Odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih] <;> decide

theorem delayedWitness (L B : Nat) :
    ∃ q ≥ B, q % 3 = 0 ∧
      firstCrossing (41 + 6144 * q) (19 + 2 * L + (39 + 10 * L + 16) / 17) := by
  let E := (39 + 10 * L + 16) / 17
  let P := 2 ^ L
  let A := 3 ^ L
  have hp : 0 < P := Nat.pow_pos (by decide)
  have hle : P ≤ A := Nat.pow_le_pow_left (by decide) L
  have ha : A % 2 = 1 := pow3Odd L
  let a := A * (19683 * 3)
  let b := A * (138 + 19683 * (3 * B)) - P
  have ham : a % 2 = 1 := by dsimp [a]; rw [Nat.mul_mod, ha] <;> decide
  have hb : b + P = A * (138 + 19683 * (3 * B)) := by
    dsimp [b]
    have : A * 1 ≤ A * (138 + 19683 * (3 * B)) :=
      Nat.mul_le_mul_left A (by omega)
    omega
  obtain ⟨t, v, ht⟩ := affineZero a b (L + E) ham
  let q := 3 * B + 3 * t
  have hmul : A * (138 + 19683 * q) = P * (2 ^ E * v + 1) := by
    have hleft : A * (138 + 19683 * q) = a * t + (b + P) := by
      rw [hb]
      dsimp [q, a]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      ac_rfl
    rw [hleft, show a * t + (b + P) = a * t + b + P by omega, ht,
      Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have hcop : ∀ k z : Nat, 3 ^ L * z % 2 ^ k = 0 → ∃ u, z = 2 ^ k * u := by
    intro k
    induction k with
    | zero => intro z _; exact ⟨z, by simp⟩
    | succ k ih =>
      intro z hz
      have hfactor : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hz
      rw [hfactor] at hw
      have hwpar : (A * z) % 2 = 0 := by
        change (3 ^ L * z) % 2 = 0
        rw [hw, Nat.mul_assoc]
        simp
      rw [Nat.mul_mod, ha, Nat.one_mul, Nat.mod_mod] at hwpar
      have hz2 : z = 2 * (z / 2) := by omega
      have heq : A * (z / 2) = 2 ^ k * w := by
        have hw' : A * (2 * (z / 2)) = (2 * 2 ^ k) * w := by
          rw [← hz2]; exact hw
        rw [show A * (2 * (z / 2)) = 2 * (A * (z / 2)) by ac_rfl,
          Nat.mul_assoc] at hw'
        omega
      obtain ⟨u, hu⟩ := ih (z / 2) (by change A * (z / 2) % _ = _; simp [heq])
      exact ⟨u, by rw [hfactor, Nat.mul_assoc, ← hu, ← hz2]⟩
  obtain ⟨u, hu⟩ := hcop L (138 + 19683 * q) (by change A * _ % P = _; simp [hmul])
  have hv : A * u = 2 ^ E * v + 1 := by
    rw [← show P * u = 138 + 19683 * q from hu.symm] at hmul
    rw [show A * (P * u) = P * (A * u) by ac_rfl] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp hmul
  refine ⟨q, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩
  exact exactCrossing q L E u v hu hv (by dsimp [E]; omega) (by dsimp [E]; omega)

-- After k shortcuts, fixing s modulo 2^k leaves an affine tail of odd slope.
theorem affineTail (k a b : Nat) (ha : a % 2 = 1) :
    ∃ m c d : Nat, m ≤ 2 * k ∧ c % 2 = 1 ∧
      ∀ s : Nat, iterate m (b + a * (2 ^ k * s)) = d + c * s := by
  induction k generalizing a b with
  | zero => exact ⟨0, a, b, by omega, ha, by simp [iterate]⟩
  | succ k ih =>
    have hscale (s : Nat) : b + a * (2 ^ (k + 1) * s) = b + 2 * (a * (2 ^ k * s)) := by
      rw [Nat.pow_succ]
      ac_rfl
    by_cases hb : b % 2 = 0
    · obtain ⟨m, c, d, hm, hc, hd⟩ := ih a (b / 2) ha
      refine ⟨1 + m, c, d, by omega, hc, fun s => ?_⟩
      rw [iterate_add, hscale]
      have hs : iterate 1 (b + 2 * (a * (2 ^ k * s))) = b / 2 + a * (2 ^ k * s) := by
        have he : (b + 2 * (a * (2 ^ k * s))) % 2 = 0 := by omega
        simp [iterate, ordinary, he] <;> omega
      rw [hs, hd]
    · have h3a : (3 * a) % 2 = 1 := by omega
      obtain ⟨m, c, d, hm, hc, hd⟩ := ih (3 * a) ((3 * b + 1) / 2) h3a
      refine ⟨2 + m, c, d, by omega, hc, fun s => ?_⟩
      rw [iterate_add, hscale]
      let x := b + 2 * (a * (2 ^ k * s))
      change iterate m (iterate 2 x) = _
      have hx : x % 2 = 1 := by dsimp [x]; omega
      have hs : iterate 2 x = (3 * b + 1) / 2 + (3 * a) * (2 ^ k * s) := by
        have hp := (oddPair x hx).1
        dsimp [x] at hp ⊢
        rw [Nat.mul_assoc 3 a]
        omega
      rw [hs, hd]

-- Preserve a chosen q modulo both 3 and 2^k while constructing a witness.
theorem witnessesInEveryDyadicClass (q₀ k B : Nat) :
    ∃ q ≥ B, (∃ s : Nat, q = q₀ + 3 * 2 ^ k * s) ∧
      ∃ m : Nat, 27 * m + 10 ≤ 44 * evenCount m (41 + 6144 * q) := by
  obtain ⟨m, c, d, _, hc, hd⟩ := affineTail k (19683 * 3) (137 + 19683 * q₀) (by decide)
  let e := 27 * (19 + m) + 10
  obtain ⟨t, v, hv⟩ := affineZero c (d + c * B) e hc
  let s := B + t
  let q := q₀ + 3 * 2 ^ k * s
  have hscale : 0 < 3 * 2 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hq : B ≤ q := by
    dsimp [q, s]
    have : 1 * (B + t) ≤ (3 * 2 ^ k) * (B + t) := Nat.mul_le_mul_right _ hscale
    omega
  have hy : 41 + 6144 * q = 2048 * (3 * q) + 41 := by omega
  have hx : iterate 19 (41 + 6144 * q) = 137 + 19683 * q := by
    rw [hy, state19]
    omega
  have harg : 137 + 19683 * q = (137 + 19683 * q₀) + (19683 * 3) * (2 ^ k * s) := by
    dsimp [q]
    rw [Nat.mul_add, Nat.mul_assoc 3 (2 ^ k) s, ← Nat.mul_assoc 19683 3 (2 ^ k * s),
      Nat.add_assoc]
  have htail : iterate (19 + m) (41 + 6144 * q) = 2 ^ e * v := by
    rw [iterate_add, hx, harg, hd, ← hv]
    dsimp [s]
    rw [Nat.mul_add]
    ac_rfl
  refine ⟨q, hq, ⟨s, rfl⟩, (19 + m) + e, ?_⟩
  rw [evenCount_add, htail, (evenRun e v).2]
  dsimp [e]
  omega

theorem shiftedSeed (q : Nat) :
    (3 * (27 + 4096 * q) + 1) / 2 = 41 + 6144 * q := by omega

example : firstCrossing ((3 * 3068731419 + 1) / 2) 48 := by
  let u := (138 + 19683 * 749202) / 2 ^ 10
  let v := (3 ^ 10 * u) / 2 ^ 9
  exact exactCrossing 749202 10 9 u v (by decide) (by decide) (by decide) (by decide)

-- The first run after the prefix is too short, but the next run gives a witness.
example : 27 * 24 + 10 ≤ 44 * evenCount 24 ((3 * 36891 + 1) / 2) := by
  decide

#print axioms exactCrossing
#print axioms delayedWitness
#print axioms witnessesInEveryDyadicClass

end CollatzFrontierDelay
