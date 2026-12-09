import Std

namespace StreamingWitnessInvariant

/-- The first `n` outputs of the evaluator on a single code. -/
def emitted {Code : Type} (eval : Code → Nat → Bool) (code : Code) : Nat → List Bool
  | 0 => []
  | n + 1 => emitted eval code n ++ [eval code n]

/-- A prefix is representable if one of the admissible codes generates it. -/
def Representable {Code : Type} (eval : Code → Nat → Bool)
    (allowed : Code → Prop) (bits : List Bool) : Prop :=
  ∃ code, allowed code ∧ emitted eval code bits.length = bits

/-- A live state contains just the depth and a representative code. -/
def Valid {Code : Type} (eval : Code → Nat → Bool) (allowed : Code → Prop)
    (bits : List Bool) : Option (Nat × Code) → Prop
  | none => ¬ Representable eval allowed bits
  | some (depth, code) =>
    depth = bits.length ∧ allowed code ∧ emitted eval code depth = bits

/-- The search interface sees the old code and one bit, never the streamed prefix. -/
def step {Code : Type} (choose : Nat → Code → Bool → Option Code)
    (state : Option (Nat × Code)) (bit : Bool) : Option (Nat × Code) :=
  state.bind fun (depth, code) => (choose depth code bit).map fun next => (depth + 1, next)

private theorem emitted_length {Code : Type} (eval : Code → Nat → Bool)
    (code : Code) (n : Nat) : (emitted eval code n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [emitted, ih]

theorem representable_of_append {Code : Type} {eval : Code → Nat → Bool}
    {allowed : Code → Prop} {bits : List Bool} {bit : Bool}
    (h : Representable eval allowed (bits ++ [bit])) :
    Representable eval allowed bits := by
  obtain ⟨code, ok, eq⟩ := h
  have eq' := congrArg (fun xs : List Bool => xs.take bits.length) eq
  have size := emitted_length eval code bits.length
  refine ⟨code, ok, ?_⟩
  have left : (emitted eval code bits.length ++ [eval code bits.length]).take bits.length =
      emitted eval code bits.length := by
    exact List.take_left' size
  have length_eq : (bits ++ [bit]).length = bits.length + 1 := by simp
  rw [length_eq, emitted, left, List.take_left] at eq'
  exact eq'

/-- Correctness of each update follows from exact search for an extending code. -/
theorem step_valid {Code : Type} (eval : Code → Nat → Bool)
    (allowed : Code → Prop) (choose : Nat → Code → Bool → Option Code)
    (sound : ∀ n code bit next, choose n code bit = some next →
      allowed next ∧ emitted eval next (n + 1) = emitted eval code n ++ [bit])
    (complete : ∀ n code bit, choose n code bit = none →
      ¬ ∃ next, allowed next ∧
        emitted eval next (n + 1) = emitted eval code n ++ [bit])
    {bits : List Bool} {state : Option (Nat × Code)} (bit : Bool)
    (valid : Valid eval allowed bits state) :
    Valid eval allowed (bits ++ [bit]) (step choose state bit) := by
  cases state with
  | none =>
    exact fun h => valid (representable_of_append h)
  | some pair =>
    obtain ⟨n, code⟩ := pair
    obtain ⟨depth, _, old⟩ := valid
    cases h : choose n code bit with
    | none =>
      simp only [step, Option.bind_some, h, Option.map_none, Valid]
      rintro ⟨next, ok, eq⟩
      apply complete n code bit h
      refine ⟨next, ok, ?_⟩
      rw [old, depth]
      simpa using eq
    | some next =>
      simp only [step, Option.bind_some, h, Option.map_some, Valid]
      obtain ⟨ok, eq⟩ := sound n code bit next h
      exact ⟨by simp [depth], ok, by simpa [old] using eq⟩

theorem fold_valid {Code : Type} (eval : Code → Nat → Bool)
    (allowed : Code → Prop) (choose : Nat → Code → Bool → Option Code)
    (sound : ∀ n code bit next, choose n code bit = some next →
      allowed next ∧ emitted eval next (n + 1) = emitted eval code n ++ [bit])
    (complete : ∀ n code bit, choose n code bit = none →
      ¬ ∃ next, allowed next ∧
        emitted eval next (n + 1) = emitted eval code n ++ [bit])
    (input bits : List Bool) (state : Option (Nat × Code))
    (valid : Valid eval allowed bits state) :
    Valid eval allowed (bits ++ input) (input.foldl (step choose) state) := by
  induction input generalizing bits state with
  | nil => simpa using valid
  | cons bit rest ih =>
    simpa [List.foldl_cons, List.append_assoc] using
      ih (bits ++ [bit]) (step choose state bit)
        (step_valid eval allowed choose sound complete bit valid)

theorem valid_isSome_iff {Code : Type} {eval : Code → Nat → Bool}
    {allowed : Code → Prop} {bits : List Bool} {state : Option (Nat × Code)}
    (valid : Valid eval allowed bits state) :
    state.isSome = true ↔ Representable eval allowed bits := by
  cases state with
  | none => simp [show ¬ Representable eval allowed bits from valid]
  | some pair =>
    obtain ⟨n, code⟩ := pair
    obtain ⟨depth, ok, eq⟩ := valid
    simp only [Option.isSome_some, true_iff]
    exact ⟨code, ok, depth ▸ eq⟩

/-- A next code can be checked by looking for a single disagreeing address. -/
theorem emitted_eq_iff {Code : Type} (eval : Code → Nat → Bool)
    (a b : Code) (n : Nat) :
    emitted eval a n = emitted eval b n ↔ ∀ i < n, eval a i = eval b i := by
  induction n with
  | zero => simp [emitted]
  | succ n ih =>
    constructor
    · intro eq i hi
      simp only [emitted] at eq
      obtain ⟨past, last⟩ := List.append_inj' eq (by rfl)
      by_cases old : i < n
      · exact ih.mp past i old
      · have atEnd : i = n := by omega
        simpa [atEnd] using last
    · intro agree
      rw [emitted, emitted, ih.mpr (fun i hi => agree i (by omega))]
      rw [agree n (by omega)]

theorem extension_iff {Code : Type} (eval : Code → Nat → Bool)
    (old next : Code) (depth : Nat) (bit : Bool) :
    emitted eval next (depth + 1) = emitted eval old depth ++ [bit] ↔
      eval next depth = bit ∧ ∀ i < depth, eval next i = eval old i := by
  rw [emitted]
  constructor
  · intro eq
    obtain ⟨past, last⟩ := List.append_inj' eq (by rfl)
    exact ⟨by simpa using last, (emitted_eq_iff eval next old depth).mp past⟩
  · rintro ⟨last, past⟩
    rw [last, (emitted_eq_iff eval next old depth).mpr past]

/-- A finite reference implementation enumerates codes. Its update can be expensive. -/
def enumerateNext {Code : Type} (eval : Code → Nat → Bool) (codes : List Code)
    (depth : Nat) (old : Code) (bit : Bool) : Option Code :=
  codes.find? fun code =>
    (emitted eval code (depth + 1) == emitted eval old depth ++ [bit])

theorem enumerateNext_valid {Code : Type} (eval : Code → Nat → Bool) (codes : List Code)
    (input bits : List Bool) (state : Option (Nat × Code))
    (valid : Valid eval (fun code => code ∈ codes) bits state) :
    Valid eval (fun code => code ∈ codes) (bits ++ input)
      (input.foldl (step (enumerateNext eval codes)) state) := by
  apply fold_valid eval (fun code => code ∈ codes) (enumerateNext eval codes) _ _ _ _ _ valid
  · intro depth old bit next found
    exact ⟨List.mem_of_find?_eq_some found, by
      simpa using List.find?_some found⟩
  · intro depth old bit missing
    rintro ⟨next, mem, eq⟩
    have fails := List.find?_eq_none.mp missing next mem
    simp [eq] at fails

/-- Start with any admissible code, if one exists. -/
def initial {Code : Type} (codes : List Code) : Option (Nat × Code) :=
  codes.head?.map (fun c => (0, c))

def streamedState {Code : Type} (eval : Code → Nat → Bool)
    (codes : List Code) (input : List Bool) : Option (Nat × Code) :=
  input.foldl (step (enumerateNext eval codes)) (initial codes)

def recognize {Code : Type} (eval : Code → Nat → Bool) (codes : List Code)
    (input : List Bool) : Bool :=
  (streamedState eval codes input).isSome

theorem streamedState_valid {Code : Type} (eval : Code → Nat → Bool)
    (codes : List Code) (input : List Bool) :
    Valid eval (fun code => code ∈ codes) input (streamedState eval codes input) := by
  have init : Valid eval (fun code => code ∈ codes) [] (initial codes) := by
    cases codes <;> simp [initial, Valid, Representable, emitted]
  simpa [streamedState] using enumerateNext_valid eval codes input [] _ init

theorem recognize_iff {Code : Type} (eval : Code → Nat → Bool) (codes : List Code)
    (input : List Bool) :
    recognize eval codes input = true ↔ Representable eval (fun code => code ∈ codes) input :=
  valid_isSome_iff (streamedState_valid eval codes input)

/-- In a live state, the code obeys its original bit budget and the depth is bounded
    by the input length. The cost of computing the next code is separate. -/
theorem live_state_budget {eval : List Bool → Nat → Bool}
    {bits code : List Bool} {depth n : Nat}
    (length : bits.length ≤ 2 ^ n)
    (valid : Valid eval (fun c => c.length ≤ (n + 1) ^ 4) bits (some (depth, code))) :
    depth ≤ 2 ^ n ∧ code.length ≤ (n + 1) ^ 4 :=
  ⟨valid.1 ▸ length, valid.2.1⟩

/-- At the same depth, the representative code alone determines the state. -/
private theorem state_eq_of_same_code {Code : Type} (eval : Code → Nat → Bool)
    (codes : List Code) (a b : List Bool) (depth : a.length = b.length)
    (eq : (streamedState eval codes a).map Prod.snd =
      (streamedState eval codes b).map Prod.snd) :
    streamedState eval codes a = streamedState eval codes b := by
  have va := streamedState_valid eval codes a
  have vb := streamedState_valid eval codes b
  cases ha : streamedState eval codes a with
  | none =>
    cases hb : streamedState eval codes b <;> simp [ha, hb] at eq ⊢
  | some sa =>
    cases hb : streamedState eval codes b with
    | none => simp [ha, hb] at eq
    | some sb =>
      have code : sa.2 = sb.2 := by simpa [ha, hb] using eq
      rw [ha] at va
      rw [hb] at vb
      obtain ⟨da, ca⟩ := sa
      obtain ⟨db, cb⟩ := sb
      have sameDepth : da = db := va.1.trans (depth.trans vb.1.symm)
      cases sameDepth
      cases code
      rfl

/-- Any family of prefixes at one depth distinguished by acceptance of a common
    suffix has at most one member per code plus one for the dead state. -/
theorem distinguishable_prefixes_le {Code : Type} (eval : Code → Nat → Bool)
    (codes : List Code) (depth : Nat) (prefixes : List (List Bool))
    (atDepth : ∀ p ∈ prefixes, p.length = depth)
    (distinguishable : prefixes.Pairwise fun a b =>
      ∃ suffix, recognize eval codes (a ++ suffix) ≠ recognize eval codes (b ++ suffix)) :
    prefixes.length ≤ codes.length + 1 := by
  let representative (bits : List Bool) := (streamedState eval codes bits).map Prod.snd
  have nodup : (prefixes.map representative).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinguishable
    intro a b ha hb different eq
    have same := state_eq_of_same_code eval codes a b ((atDepth a ha).trans (atDepth b hb).symm) eq
    obtain ⟨suffix, diff⟩ := different
    apply diff
    simpa [recognize, streamedState, List.foldl_append] using
      congrArg (fun state => (suffix.foldl (step (enumerateNext eval codes)) state).isSome) same
  have subset : prefixes.map representative ⊆ none :: codes.map some := by
    intro code mem
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp mem
    have valid := streamedState_valid eval codes bits
    cases state : streamedState eval codes bits with
    | none => simp [representative, state]
    | some pair =>
      rw [state] at valid
      obtain ⟨n, c⟩ := pair
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, valid.2.1, by simp [representative, state]⟩)
  simpa [Nat.add_comm] using nodup.length_le_of_subset subset

/-- Enumerate all binary strings of length at most the code budget. -/
def shortCodes : Nat → List (List Bool)
  | 0 => [[]]
  | budget + 1 => [] :: (shortCodes budget).flatMap fun c => [false :: c, true :: c]

theorem mem_shortCodes (budget : Nat) (bits : List Bool) :
    bits ∈ shortCodes budget ↔ bits.length ≤ budget := by
  induction budget generalizing bits with
  | zero => cases bits <;> simp [shortCodes]
  | succ budget ih =>
    cases bits with
    | nil => simp [shortCodes]
    | cons bit rest =>
      cases bit <;> simp [shortCodes, ih, Nat.succ_le_succ_iff]

private theorem double_length (codes : List (List Bool)) :
    (codes.flatMap fun c => [false :: c, true :: c]).length = 2 * codes.length := by
  induction codes with
  | nil => rfl
  | cons c codes ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem shortCodes_length_add_one (budget : Nat) :
    (shortCodes budget).length + 1 = 2 ^ (budget + 1) := by
  induction budget with
  | zero => rfl
  | succ budget ih =>
    rw [Nat.pow_succ 2 (budget + 1)]
    simp only [shortCodes, List.length_cons, double_length]
    omega

/-- At the exact H3 code budget, distinct fixed-depth suffix responses can force
    at most this many states, independently of the evaluator. -/
theorem h3_distinguishable_prefixes_le (eval : List Bool → Nat → Bool)
    (n depth : Nat) (prefixes : List (List Bool))
    (atDepth : ∀ p ∈ prefixes, p.length = depth)
    (distinguishable : prefixes.Pairwise fun a b =>
      ∃ suffix,
        recognize eval (shortCodes ((n + 1) ^ 4)) (a ++ suffix) ≠
        recognize eval (shortCodes ((n + 1) ^ 4)) (b ++ suffix)) :
    prefixes.length ≤ 2 ^ ((n + 1) ^ 4 + 1) := by
  rw [← shortCodes_length_add_one]
  exact distinguishable_prefixes_le eval _ depth prefixes atDepth distinguishable

namespace CatalogueAddress

def index (addr : List Bool) : Nat :=
  addr.foldl (fun j b => 2 * j + cond b 1 0) 0

def decode : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, j => decode n (j / 2) ++ [j % 2 == 1]

private theorem index_snoc (addr : List Bool) (bit : Bool) :
    index (addr ++ [bit]) = 2 * index addr + cond bit 1 0 := by
  simp [index, List.foldl_append]

private theorem decode_length (n j : Nat) : (decode n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [decode, ih]

private theorem divide_bound (n j : Nat) (h : j < 2 ^ (n + 1)) :
    j / 2 < 2 ^ n := by
  rw [Nat.pow_succ] at h
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h

theorem index_decode (n j : Nat) (h : j < 2 ^ n) : index (decode n j) = j := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using h
    subst j
    rfl
  | succ n ih =>
    rw [decode, index_snoc, ih _ (divide_bound n j h)]
    have parity : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases parity with even | odd
    · simp [even] <;> omega
    · simp [odd] <;> omega

theorem decode_index (addr : List Bool) :
    index addr < 2 ^ addr.length ∧ decode addr.length (index addr) = addr := by
  suffices aux : ∀ xs : List Bool,
      index xs.reverse < 2 ^ xs.reverse.length ∧
        decode xs.reverse.length (index xs.reverse) = xs.reverse by
    simpa using aux addr.reverse
  intro xs
  induction xs with
  | nil => exact ⟨by decide, rfl⟩
  | cons b xs ih =>
    rw [List.reverse_cons, index_snoc, List.length_append]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_succ]
    rw [decode]
    rcases ih with ⟨bound, inverse⟩
    simp only [List.length_reverse] at bound inverse ⊢
    cases b
    · simp only [Bool.cond_false, Nat.add_zero]
      have quotient : (2 * index xs.reverse) / 2 = index xs.reverse := by omega
      have parity : (2 * index xs.reverse) % 2 = 0 := by omega
      rw [quotient, parity, inverse]
      exact ⟨by omega, rfl⟩
    · simp only [Bool.cond_true]
      have quotient : (2 * index xs.reverse + 1) / 2 = index xs.reverse := by omega
      have parity : (2 * index xs.reverse + 1) % 2 = 1 := by omega
      rw [quotient, parity, inverse]
      exact ⟨by omega, rfl⟩

private theorem emitted_at {Code : Type} (eval : Code → Nat → Bool) (code : Code)
    (n j : Nat) (h : j < n) :
    (emitted eval code n)[j]'(by simpa [emitted_length] using h) = eval code j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases earlier : j < n
    · simp only [emitted]
      rw [List.getElem_append_left (by simpa [emitted_length] using earlier)]
      exact ih earlier
    · have eq : j = n := by omega
      subst j
      simp only [emitted]
      rw [List.getElem_append_right (by simp [emitted_length])]
      simp [emitted_length]

/-- The representability test uses exactly the address encoding and code budget in R2.H3. -/
def ShortTable (eval : List Bool × List Bool → Bool) (n : Nat) (table : List Bool) : Prop :=
  ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
    ∀ addr : List Bool, addr.length = n → eval (code, addr) = (table[index addr]?).getD false

theorem recognize_exact_table (eval : List Bool × List Bool → Bool) (n : Nat)
    (table : List Bool) (length : table.length = 2 ^ n) :
    recognize (fun code j => eval (code, decode n j)) (shortCodes ((n + 1) ^ 4)) table = true ↔
      ShortTable eval n table := by
  rw [recognize_iff]
  constructor
  · rintro ⟨code, allowed, renders⟩
    refine ⟨code, (mem_shortCodes _ _).mp allowed, ?_⟩
    intro addr size
    obtain ⟨bounded, inverse⟩ := decode_index addr
    rw [size] at inverse bounded
    have h : index addr < table.length := by omega
    have eq := congrArg (fun xs : List Bool => (xs[index addr]?).getD false) renders
    change ((emitted (fun c j => eval (c, decode n j)) code table.length)[index addr]?).getD
      false = _ at eq
    have hEmit : index addr < (emitted (fun c j => eval (c, decode n j)) code table.length).length := by
      simpa [emitted_length] using h
    rw [List.getElem?_eq_getElem hEmit, Option.getD_some, emitted_at _ _ _ _ h] at eq
    simpa [inverse] using eq
  · rintro ⟨code, allowed, correct⟩
    refine ⟨code, (mem_shortCodes _ _).mpr allowed, ?_⟩
    apply List.ext_getElem (emitted_length _ _ _)
    intro j _ hj
    rw [emitted_at _ _ _ _ hj]
    have lookup := correct (decode n j) (decode_length n j)
    rwa [index_decode n j (by omega), List.getElem?_eq_getElem hj, Option.getD_some] at lookup

/-- A same-depth distinguishing-prefix argument for the exact catalogue language
    cannot force more states than the code budget and a dead flag permit. -/
theorem exact_distinguishable_prefixes_le (eval : List Bool × List Bool → Bool)
    (n depth : Nat) (prefixes : List (List Bool))
    (atDepth : ∀ p ∈ prefixes, p.length = depth)
    (distinguishable : prefixes.Pairwise fun a b =>
      ∃ suffix, (a ++ suffix).length = 2 ^ n ∧ (b ++ suffix).length = 2 ^ n ∧
        ¬ (ShortTable eval n (a ++ suffix) ↔ ShortTable eval n (b ++ suffix))) :
    prefixes.length ≤ 2 ^ ((n + 1) ^ 4 + 1) := by
  apply h3_distinguishable_prefixes_le (fun code j => eval (code, decode n j))
    n depth prefixes atDepth
  apply List.Pairwise.imp _ distinguishable
  intro a b different
  obtain ⟨suffix, ha, hb, h⟩ := different
  refine ⟨suffix, ?_⟩
  intro same
  apply h
  rw [← recognize_exact_table eval n _ ha, ← recognize_exact_table eval n _ hb, same]

end CatalogueAddress

#print axioms representable_of_append
#print axioms fold_valid
#print axioms valid_isSome_iff
#print axioms extension_iff
#print axioms live_state_budget
#print axioms recognize_iff
#print axioms h3_distinguishable_prefixes_le
#print axioms CatalogueAddress.recognize_exact_table
#print axioms CatalogueAddress.exact_distinguishable_prefixes_le

end StreamingWitnessInvariant
