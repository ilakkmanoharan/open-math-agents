import Lean

namespace CollatzFrontierDelay

def ordinary (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3*n+1

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => ordinary (iterate k n)

def evenCount : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => evenCount k n + (if iterate k n % 2 = 0 then 1 else 0)

theorem state0 (q : Nat) : iterate 0 (2048*q+41) = 2048*q+41 := by
  rfl

theorem count0 (q : Nat) : evenCount 0 (2048*q+41) = 0 := by
  rfl

theorem state1 (q : Nat) : iterate 1 (2048*q+41) = 6144*q+124 := by
  unfold iterate
  rw [state0]
  unfold ordinary
  split <;> omega

theorem count1 (q : Nat) : evenCount 1 (2048*q+41) = 0 := by
  unfold evenCount
  rw [count0, state0]
  split <;> omega

theorem state2 (q : Nat) : iterate 2 (2048*q+41) = 3072*q+62 := by
  unfold iterate
  rw [state1]
  unfold ordinary
  split <;> omega

theorem count2 (q : Nat) : evenCount 2 (2048*q+41) = 1 := by
  unfold evenCount
  rw [count1, state1]
  split <;> omega

theorem state3 (q : Nat) : iterate 3 (2048*q+41) = 1536*q+31 := by
  unfold iterate
  rw [state2]
  unfold ordinary
  split <;> omega

theorem count3 (q : Nat) : evenCount 3 (2048*q+41) = 2 := by
  unfold evenCount
  rw [count2, state2]
  split <;> omega

theorem state4 (q : Nat) : iterate 4 (2048*q+41) = 4608*q+94 := by
  unfold iterate
  rw [state3]
  unfold ordinary
  split <;> omega

theorem count4 (q : Nat) : evenCount 4 (2048*q+41) = 2 := by
  unfold evenCount
  rw [count3, state3]
  split <;> omega

theorem state5 (q : Nat) : iterate 5 (2048*q+41) = 2304*q+47 := by
  unfold iterate
  rw [state4]
  unfold ordinary
  split <;> omega

theorem count5 (q : Nat) : evenCount 5 (2048*q+41) = 3 := by
  unfold evenCount
  rw [count4, state4]
  split <;> omega

theorem state6 (q : Nat) : iterate 6 (2048*q+41) = 6912*q+142 := by
  unfold iterate
  rw [state5]
  unfold ordinary
  split <;> omega

theorem count6 (q : Nat) : evenCount 6 (2048*q+41) = 3 := by
  unfold evenCount
  rw [count5, state5]
  split <;> omega

theorem state7 (q : Nat) : iterate 7 (2048*q+41) = 3456*q+71 := by
  unfold iterate
  rw [state6]
  unfold ordinary
  split <;> omega

theorem count7 (q : Nat) : evenCount 7 (2048*q+41) = 4 := by
  unfold evenCount
  rw [count6, state6]
  split <;> omega

theorem state8 (q : Nat) : iterate 8 (2048*q+41) = 10368*q+214 := by
  unfold iterate
  rw [state7]
  unfold ordinary
  split <;> omega

theorem count8 (q : Nat) : evenCount 8 (2048*q+41) = 4 := by
  unfold evenCount
  rw [count7, state7]
  split <;> omega

theorem state9 (q : Nat) : iterate 9 (2048*q+41) = 5184*q+107 := by
  unfold iterate
  rw [state8]
  unfold ordinary
  split <;> omega

theorem count9 (q : Nat) : evenCount 9 (2048*q+41) = 5 := by
  unfold evenCount
  rw [count8, state8]
  split <;> omega

theorem state10 (q : Nat) : iterate 10 (2048*q+41) = 15552*q+322 := by
  unfold iterate
  rw [state9]
  unfold ordinary
  split <;> omega

theorem count10 (q : Nat) : evenCount 10 (2048*q+41) = 5 := by
  unfold evenCount
  rw [count9, state9]
  split <;> omega

theorem state11 (q : Nat) : iterate 11 (2048*q+41) = 7776*q+161 := by
  unfold iterate
  rw [state10]
  unfold ordinary
  split <;> omega

theorem count11 (q : Nat) : evenCount 11 (2048*q+41) = 6 := by
  unfold evenCount
  rw [count10, state10]
  split <;> omega

theorem state12 (q : Nat) : iterate 12 (2048*q+41) = 23328*q+484 := by
  unfold iterate
  rw [state11]
  unfold ordinary
  split <;> omega

theorem count12 (q : Nat) : evenCount 12 (2048*q+41) = 6 := by
  unfold evenCount
  rw [count11, state11]
  split <;> omega

theorem state13 (q : Nat) : iterate 13 (2048*q+41) = 11664*q+242 := by
  unfold iterate
  rw [state12]
  unfold ordinary
  split <;> omega

theorem count13 (q : Nat) : evenCount 13 (2048*q+41) = 7 := by
  unfold evenCount
  rw [count12, state12]
  split <;> omega

theorem state14 (q : Nat) : iterate 14 (2048*q+41) = 5832*q+121 := by
  unfold iterate
  rw [state13]
  unfold ordinary
  split <;> omega

theorem count14 (q : Nat) : evenCount 14 (2048*q+41) = 8 := by
  unfold evenCount
  rw [count13, state13]
  split <;> omega

theorem state15 (q : Nat) : iterate 15 (2048*q+41) = 17496*q+364 := by
  unfold iterate
  rw [state14]
  unfold ordinary
  split <;> omega

theorem count15 (q : Nat) : evenCount 15 (2048*q+41) = 8 := by
  unfold evenCount
  rw [count14, state14]
  split <;> omega

theorem state16 (q : Nat) : iterate 16 (2048*q+41) = 8748*q+182 := by
  unfold iterate
  rw [state15]
  unfold ordinary
  split <;> omega

theorem count16 (q : Nat) : evenCount 16 (2048*q+41) = 9 := by
  unfold evenCount
  rw [count15, state15]
  split <;> omega

theorem state17 (q : Nat) : iterate 17 (2048*q+41) = 4374*q+91 := by
  unfold iterate
  rw [state16]
  unfold ordinary
  split <;> omega

theorem count17 (q : Nat) : evenCount 17 (2048*q+41) = 10 := by
  unfold evenCount
  rw [count16, state16]
  split <;> omega

theorem state18 (q : Nat) : iterate 18 (2048*q+41) = 13122*q+274 := by
  unfold iterate
  rw [state17]
  unfold ordinary
  split <;> omega

theorem count18 (q : Nat) : evenCount 18 (2048*q+41) = 10 := by
  unfold evenCount
  rw [count17, state17]
  split <;> omega

theorem state19 (q : Nat) : iterate 19 (2048*q+41) = 6561*q+137 := by
  unfold iterate
  rw [state18]
  unfold ordinary
  split <;> omega

theorem count19 (q : Nat) : evenCount 19 (2048*q+41) = 11 := by
  unfold evenCount
  rw [count18, state18]
  split <;> omega

theorem deficitAt19 (q : Nat) :
    27*19+10 = 44*evenCount 19 (2048*q+41)+39 := by
  rw [count19]

theorem allEarlyDeficitsPositive (q m : Nat) (hm : m ≤ 19) :
    44*evenCount m (2048*q+41) < 27*m+10 := by
  have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [count0] <;> decide
  · rw [count1] <;> decide
  · rw [count2] <;> decide
  · rw [count3] <;> decide
  · rw [count4] <;> decide
  · rw [count5] <;> decide
  · rw [count6] <;> decide
  · rw [count7] <;> decide
  · rw [count8] <;> decide
  · rw [count9] <;> decide
  · rw [count10] <;> decide
  · rw [count11] <;> decide
  · rw [count12] <;> decide
  · rw [count13] <;> decide
  · rw [count14] <;> decide
  · rw [count15] <;> decide
  · rw [count16] <;> decide
  · rw [count17] <;> decide
  · rw [count18] <;> decide
  · rw [count19] <;> decide

end CollatzFrontierDelay
