import StreamingWitnessInvariant

namespace StreamingAdviceReduction

open StreamingWitnessInvariant

abbrev Bits := List Bool

/-- The common prefix depends only on the input length. The marker makes every
    valid payload distinct from an all-zero table. -/
def tagged (n : Nat) (x : Bits) : Bits :=
  List.replicate (2 ^ n - (x.length + 1)) false ++ true :: x

theorem tagged_length (n : Nat) (x : Bits) (fits : x.length + 1 ≤ 2 ^ n) :
    (tagged n x).length = 2 ^ n := by
  simp [tagged]
  omega

private theorem marker_location (n : Nat) (x : Bits) :
    (tagged n x).findIdx? id = some (2 ^ n - (x.length + 1)) := by
  simp [tagged, List.findIdx?_cons]

theorem tagged_injective (n : Nat) (x y : Bits) (eq : tagged n x = tagged n y) : x = y := by
  have marker := congrArg (List.findIdx? id) eq
  rw [marker_location, marker_location, Option.some.injEq] at marker
  unfold tagged at eq
  rw [marker] at eq
  have tails := List.append_cancel_left eq
  exact List.cons.inj tails |>.2

theorem tagged_ne_zero (n : Nat) (x : Bits) :
    tagged n x ≠ List.replicate (2 ^ n) false := by
  intro eq
  have marker : true ∈ tagged n x := by simp [tagged]
  rw [eq] at marker
  simp at marker

/-- If every admissible code renders either an accepted payload or the all-zero
    table, and each accepted payload has a code, the tagged embedding is exact. -/
theorem tagged_embedding {Code : Type} (n : Nat) (allowed : Code → Prop)
    (accepts : Bits → Prop) (render : Code → Bits)
    (sound : ∀ c, allowed c →
      render c = List.replicate (2 ^ n) false ∨
        ∃ y, accepts y ∧ render c = tagged n y)
    (complete : ∀ x, accepts x → x.length + 1 ≤ 2 ^ n →
      ∃ c, allowed c ∧ render c = tagged n x)
    (x : Bits) (fits : x.length + 1 ≤ 2 ^ n) :
    (∃ c, allowed c ∧ render c = tagged n x) ↔ accepts x := by
  constructor
  · rintro ⟨c, hc, eq⟩
    rcases sound c hc with zero | ⟨y, hy, rendered⟩
    · exact False.elim (tagged_ne_zero n x (eq.symm.trans zero))
    · have same := tagged_injective n y x (rendered.symm.trans eq)
      exact same ▸ hy
  · exact fun hx => complete x hx fits

/-- Replay after the fixed prefix; computing the advice itself is unnecessary. -/
theorem replay_from_advice {State : Type} (n m : Nat) (x : Bits)
    (length : x.length = m) (init : State) (step : State → Bool → State) :
    (tagged n x).foldl step init =
      x.foldl step (step ((List.replicate (2 ^ n - (m + 1)) false).foldl step init) true) := by
  simp [tagged, length, List.foldl_append]

/-- On the exact R2.H3 state-length premise, the saved state is polynomial-length
    advice at arity n; processing the input requires just m additional updates. -/
theorem advice_length_bound (n m k : Nat) (init : Bits) (step : Bits → Bool → Bits)
    (bounded : ∀ bits : Bits, bits.length ≤ 2 ^ n →
      (bits.foldl step init).length ≤ (n + 1) ^ k + k) :
    ((List.replicate (2 ^ n - (m + 1)) false ++ [true]).foldl step init).length ≤
      (n + 1) ^ k + k := by
  apply bounded
  simp
  have positive : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

#print axioms tagged_embedding
#print axioms replay_from_advice
#print axioms advice_length_bound

end StreamingAdviceReduction
