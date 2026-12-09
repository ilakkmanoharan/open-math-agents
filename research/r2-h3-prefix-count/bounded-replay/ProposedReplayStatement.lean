import FormalConjecturesForMathlib.Computability.Complexity

-- Source: @gearashi, Left to Solve PR #194520, commit 1bd6713d989f3a70440974476861432e77f0f13e.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2

open ComplexityTheory

def H3 : Prop :=
  ∀ (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (b : Polynomial ℕ),
    IsPolyTime step → IsPolyTime out →
    ∃ replay : (List Bool × List Bool) → Bool, IsPolyTime replay ∧
      ∀ s bits : List Bool,
        (∀ pre rest : List Bool, pre ++ rest = bits →
          (pre.foldl (fun st bit => step (st, bit)) s).length ≤ b.eval bits.length) →
        replay (s, bits) = out (bits.foldl (fun st bit => step (st, bit)) s)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2
