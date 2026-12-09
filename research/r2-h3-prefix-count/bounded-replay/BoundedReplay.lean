import ReplayCombinators
import ProposedReplayStatement

-- Credit: @ilakkmanoharan
-- Applies the credited TM2 combinators in ReplayCombinators.lean.

namespace BoundedReplay

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib

abbrev Bits := List Bool
abbrev CappedState := Bits × Bits

/-- The first field is unary fuel for a state-length cap. -/
def update (step : (Bits × Bool) → Bits) : (CappedState × Bool) → CappedState :=
  fun p => (p.1.1, (step (p.1.2, p.2)).take p.1.1.length)

def run (step : (Bits × Bool) → Bits) (q : Polynomial ℕ) (p : Bits × Bits) : CappedState :=
  p.2.foldl (fun s bit => update step (s, bit)) (List.replicate (q.eval p.2.length) false, p.1)

private theorem update_time (step : (Bits × Bool) → Bits) (hs : IsPolyTime step) :
    IsPolyTime (update step) := by
  have cap : IsPolyTime (fun p : CappedState × Bool => p.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have curr : IsPolyTime (fun p : CappedState × Bool => p.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have next : IsPolyTime (fun p : CappedState × Bool => step (p.1.2, p.2)) :=
    isPolyTime_comp' hs (isPolyTime_pair curr isPolyTime_snd)
  have count := isPolyTime_comp' BoundedWitness.time_length cap
  exact isPolyTime_pair cap
    (isPolyTime_comp' (OMA.GapListTakeTime.isPolyTime_take false) (isPolyTime_pair count next))

private theorem fold_shape (step : (Bits × Bool) → Bits)
    (bits : Bits) (s : CappedState) :
    let t := bits.foldl (fun st bit => update step (st, bit)) s
    t.1 = s.1 ∧ t.2.length ≤ max s.1.length s.2.length := by
  induction bits generalizing s with
  | nil => exact ⟨rfl, Nat.le_max_right _ _⟩
  | cons bit rest ih =>
    rw [List.foldl_cons]
    have h := ih (update step (s, bit))
    refine ⟨h.1, h.2.trans ?_⟩
    apply max_le
    · exact Nat.le_max_left _ _
    · exact (by simp [update] : (update step (s, bit)).2.length ≤ s.1.length).trans
        (Nat.le_max_left _ _)

private theorem bits_encode_length (xs : Bits) : (bitEncode xs).length = 3 * xs.length := by
  exact StreamingPayload.bitEncode_length xs

private theorem pair_encode_length (s : CappedState) :
    (bitEncode s).length = 6 * s.1.length + 1 + 3 * s.2.length := by
  change (delimit (bitEncode s.1) ++ bitEncode s.2).length = _
  simp [length_delimit, bits_encode_length]
  omega

private theorem fold_time (step : (Bits × Bool) → Bits) (hs : IsPolyTime step) :
    IsPolyTime (fun p : CappedState × Bits =>
      p.2.foldl (fun s bit => update step (s, bit)) p.1) := by
  apply OMA.R1TypedLists.foldl_bound_from_prefix (update step) (update_time step hs) false
    (9 * Polynomial.X + 1)
  intro p i
  obtain ⟨cap, state⟩ := fold_shape step (p.2.take i) p.1
  let t := (p.2.take i).foldl (fun s bit => update step (s, bit)) p.1
  change t.1 = p.1.1 at cap
  change t.2.length ≤ max p.1.1.length p.1.2.length at state
  have input : (bitEncode p.1).length ≤ (bitEncode p).length := by
    change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp [length_delimit]
    omega
  rw [pair_encode_length] at input
  change (bitEncode t).length ≤ _
  rw [pair_encode_length, cap]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem run_time (step : (Bits × Bool) → Bits) (q : Polynomial ℕ)
    (hs : IsPolyTime step) : IsPolyTime (run step q) := by
  have fuel : IsPolyTime (fun p : Bits × Bits => List.replicate (q.eval p.2.length) false) :=
    isPolyTime_comp' (isPolyTime_unaryPoly q) isPolyTime_snd
  have setup : IsPolyTime (fun p : Bits × Bits =>
      ((List.replicate (q.eval p.2.length) false, p.1), p.2)) :=
    isPolyTime_pair (isPolyTime_pair fuel isPolyTime_fst) isPolyTime_snd
  change IsPolyTime (fun p : Bits × Bits =>
    p.2.foldl (fun s bit => update step (s, bit)) (List.replicate (q.eval p.2.length) false, p.1))
  exact isPolyTime_comp' (fold_time step hs) setup

private theorem run_agrees (step : (Bits × Bool) → Bits) (bits : Bits)
    (cap s : Bits)
    (bounded : ∀ pre rest : Bits, pre ++ rest = bits →
      (pre.foldl (fun st bit => step (st, bit)) s).length ≤ cap.length) :
    (bits.foldl (fun st bit => update step (st, bit)) (cap, s)).2 =
      bits.foldl (fun st bit => step (st, bit)) s := by
  induction bits generalizing s with
  | nil => rfl
  | cons bit bits ih =>
    have first := bounded [bit] bits rfl
    change (step (s, bit)).length ≤ cap.length at first
    simp only [List.foldl_cons, update, List.take_of_length_le first]
    apply ih
    intro pre rest eq
    exact bounded (bit :: pre) rest (by simp [eq])

theorem compile (step : (Bits × Bool) → Bits) (out : Bits → Bool) (b : Polynomial ℕ)
    (hs : IsPolyTime step) (ho : IsPolyTime out) :
    ∃ replay : (Bits × Bits) → Bool, IsPolyTime replay ∧
      ∀ s bits : Bits,
        (∀ pre rest : Bits, pre ++ rest = bits →
          (pre.foldl (fun st bit => step (st, bit)) s).length ≤ b.eval bits.length) →
        replay (s, bits) = out (bits.foldl (fun st bit => step (st, bit)) s) := by
  refine ⟨fun p => out (run step b p).2,
    isPolyTime_comp' ho (isPolyTime_comp' isPolyTime_snd (run_time step b hs)), ?_⟩
  intro s bits bounded
  exact congrArg out (run_agrees step bits (List.replicate (b.eval bits.length) false) s
    (by simpa using bounded))

end BoundedReplay

#print axioms BoundedReplay.compile

theorem proposedReplay : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3 :=
  BoundedReplay.compile

#print axioms proposedReplay
