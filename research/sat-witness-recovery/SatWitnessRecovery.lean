import SatBoundary

namespace SatBoundary.WitnessRecovery

open ResidualSubsumption (Satisfies)

abbrev Trace := List (Nat × Bool)

def readback : Trace → Assignment
  | [] => fun _ => false
  | (v, bit) :: parent => fun x => if x = v then bit else readback parent x

def mask (assigned : List Nat) (x : Nat) : Bool := assigned.contains x

def complete (assigned : List Nat) (trace : Trace) (tail : Assignment) : Assignment :=
  fun x => if mask assigned x then readback trace x else tail x

def key (f : CNF) (assigned : List Nat) (trace : Trace) : CNF :=
  residual f (mask assigned) (readback trace)

/-- A residual describes exactly which assignments to the remaining variables work. -/
theorem completion_iff (f : CNF) (assigned : List Nat) (t : Trace) (a : Assignment) :
    Satisfies (complete assigned t a) f ↔ Satisfies a (key f assigned t) := by
  constructor
  · intro holds c hc
    obtain ⟨orig, ho, eq⟩ := List.mem_filterMap.mp hc
    unfold restrictClause at eq
    split at eq
    · contradiction
    · rename_i noHit
      simp only [Option.some.injEq] at eq
      subst c
      obtain ⟨l, hl, value⟩ := holds orig ho
      have unassigned : mask assigned l.1 = false := by
        cases h : mask assigned l.1
        · rfl
        · exfalso
          apply noHit
          exact List.any_eq_true.mpr ⟨l, hl, by simpa [complete, h] using value⟩
      exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [unassigned]⟩,
        by simpa [complete, unassigned] using value⟩
  · intro holds orig ho
    by_cases hit : orig.any (fun l => mask assigned l.1 && (readback t l.1 == l.2)) = true
    · obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp hit
      have parts := Bool.and_eq_true_iff.mp hv
      exact ⟨l, hl, by simpa [complete, parts.1] using parts.2⟩
    · have mem : orig.filter (fun l => !mask assigned l.1) ∈ key f assigned t :=
        List.mem_filterMap.mpr ⟨orig, ho, by simp [restrictClause, hit]⟩
      obtain ⟨l, hl, hv⟩ := holds _ mem
      obtain ⟨hl, hm⟩ := List.mem_filter.mp hl
      exact ⟨l, hl, by simpa [complete, show mask assigned l.1 = false by simpa using hm] using hv⟩

private theorem live_of_no_empty {f : CNF} {assigned : List Nat} {t : Trace}
    (h : [] ∉ key f assigned t) : survives f (mask assigned) (readback t) := by
  intro c hc full
  by_cases hit : c.any (fun l => mask assigned l.1 && (readback t l.1 == l.2)) = true
  · exact hit
  exfalso
  apply h
  apply List.mem_filterMap.mpr
  refine ⟨c, hc, ?_⟩
  have empty : c.filter (fun l => !mask assigned l.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    simp [full l hl]
  simp [restrictClause, hit, empty]

/-- Keep one representative per residual and discard empty clauses.
    Each trace node stores a branch choice and its parent trace. -/
def retain (f : CNF) (assigned : List Nat) : List Trace → List Trace
  | [] => []
  | t :: rest =>
    let kept := retain f assigned rest
    if (key f assigned t).contains [] || (kept.map (key f assigned)).contains (key f assigned t)
    then kept else t :: kept

private theorem retain_subset (f : CNF) (assigned : List Nat) (ts : List Trace) :
    retain f assigned ts ⊆ ts := by
  induction ts with
  | nil => simp [retain]
  | cons t rest ih =>
    intro s hs
    simp only [retain] at hs
    split at hs
    · exact List.mem_cons_of_mem _ (ih hs)
    · exact (List.mem_cons.mp hs).elim (fun eq => eq ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (ih h))

private theorem retain_properties (f : CNF) (assigned : List Nat) (ts : List Trace) :
    (∀ t ∈ retain f assigned ts, [] ∉ key f assigned t) ∧
      ((retain f assigned ts).map (key f assigned)).Nodup := by
  induction ts with
  | nil => simp [retain]
  | cons t rest ih =>
    simp only [retain]
    split
    · exact ih
    · rename_i h
      have absent : [] ∉ key f assigned t := by
        intro mem
        simp [mem] at h
      have fresh : key f assigned t ∉ (retain f assigned rest).map (key f assigned) := by
        intro mem
        simp [mem] at h
      exact ⟨fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq ▸ absent) (ih.1 s), by simpa [fresh] using ih.2⟩

private theorem retain_covers (f : CNF) (assigned : List Nat) (ts : List Trace)
    (t : Trace) (ht : t ∈ ts) (live : [] ∉ key f assigned t) :
    ∃ s ∈ retain f assigned ts, key f assigned s = key f assigned t := by
  induction ts with
  | nil => simp at ht
  | cons head rest ih =>
    simp only [retain]
    split
    · rename_i h
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [live] at h
        exact h
      · exact ih ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨t, by simp, rfl⟩
      · obtain ⟨s, hs, eq⟩ := ih ht
        exact ⟨s, List.mem_cons_of_mem _ hs, eq⟩

def children (v : Nat) (ts : List Trace) : List Trace :=
  ts.flatMap fun t => [(v, false) :: t, (v, true) :: t]

def run (f : CNF) (assigned : List Nat) (ts : List Trace) :
    List Nat → List Trace × Nat
  | [] => (ts, 0)
  | v :: rest =>
    let generated := children v ts
    let next := run f (v :: assigned) (retain f (v :: assigned) generated) rest
    (next.1, generated.length + next.2)

/-- Return the chosen branch bits in reverse order, with shared parent tails. -/
def recoverTrace (f : CNF) (order : List Nat) : Option Trace :=
  let result := run f [] (retain f [] [[]]) order
  result.1.find? (fun t => (key f order.reverse t).isEmpty)

/-- Reconstruct an assignment from a successful trace. Unrecorded bits default to false. -/
def recover (f : CNF) (order : List Nat) : Option Assignment :=
  (recoverTrace f order).map readback

private theorem complete_cons (assigned : List Nat) (t : Trace) (a : Assignment)
    (v : Nat) (fresh : v ∉ assigned) :
    complete (v :: assigned) ((v, complete assigned t a v) :: t) a =
      complete assigned t a := by
  funext x
  by_cases eq : x = v
  · subst x
    simp [complete, mask, readback, fresh]
  · simp [complete, mask, readback, eq]

private theorem retains_solution {f : CNF} {assigned : List Nat} {ts : List Trace}
    {t : Trace} {a : Assignment} (mem : t ∈ ts)
    (sat : Satisfies (complete assigned t a) f) :
    ∃ s ∈ retain f assigned ts, Satisfies (complete assigned s a) f := by
  have holds := (completion_iff f assigned t a).mp sat
  have live : [] ∉ key f assigned t := by
    intro empty
    simpa using holds [] empty
  obtain ⟨s, hs, eq⟩ := retain_covers f assigned ts t mem live
  exact ⟨s, hs, (completion_iff f assigned s a).mpr (eq ▸ holds)⟩

private theorem run_preserves_solution (f : CNF) (rest assigned : List Nat)
    (ts : List Trace) (a : Assignment)
    (nodup : (rest.reverse ++ assigned).Nodup)
    (sol : ∃ t ∈ ts, Satisfies (complete assigned t a) f) :
    ∃ t ∈ (run f assigned ts rest).1,
      Satisfies (complete (rest.reverse ++ assigned) t a) f := by
  induction rest generalizing assigned ts with
  | nil => simpa [run] using sol
  | cons v rest ih =>
    have fresh : v ∉ assigned := by
      have valid : (rest.reverse ++ v :: assigned).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using nodup
      exact (List.nodup_cons.mp (List.nodup_append.mp valid).2.1).1
    obtain ⟨t, ht, sat⟩ := sol
    let bit := complete assigned t a v
    have mem : (v, bit) :: t ∈ children v ts := by
      apply List.mem_flatMap.mpr
      refine ⟨t, ht, ?_⟩
      cases bit <;> simp
    have childSat : Satisfies (complete (v :: assigned) ((v, bit) :: t) a) f := by
      rwa [complete_cons assigned t a v fresh]
    simpa [run, List.reverse_cons, List.append_assoc] using
      ih (v :: assigned) (retain f (v :: assigned) (children v ts))
        (by simpa [List.reverse_cons, List.append_assoc] using nodup)
        (retains_solution mem childSat)

private theorem key_empty_of_covered_solution {f : CNF} {assigned : List Nat}
    {t : Trace} {a : Assignment}
    (covers : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ assigned)
    (sat : Satisfies (complete assigned t a) f) : key f assigned t = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨orig, ho, eq⟩ := List.mem_filterMap.mp hc
  obtain ⟨l, hl, hv⟩ := sat orig ho
  have yes : mask assigned l.1 = true := by simp [mask, covers orig ho l hl]
  have hit : orig.any (fun l => mask assigned l.1 && (readback t l.1 == l.2)) = true :=
    List.any_eq_true.mpr ⟨l, hl, by simpa [complete, yes] using hv⟩
  simp [restrictClause, hit] at eq

theorem recover_sound {f : CNF} {order : List Nat} {a : Assignment}
    (h : recover f order = some a) : Satisfies a f := by
  obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have empty : key f order.reverse t = [] := by
    simpa using List.find?_some found
  have sat := (completion_iff f order.reverse t (readback t)).mpr
    (by simp [empty, Satisfies])
  have eq : complete order.reverse t (readback t) = readback t := by
    funext x
    simp [complete]
  rwa [eq] at sat

theorem recover_complete {f : CNF} {order : List Nat}
    (nodup : order.Nodup) (covers : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ order)
    (sat : ∃ a, Satisfies a f) : ∃ a, recover f order = some a := by
  obtain ⟨a, ha⟩ := sat
  have rootSat : Satisfies (complete [] [] a) f := by exact ha
  obtain ⟨t, ht, solved⟩ := run_preserves_solution f order [] (retain f [] [[]]) a
    (by simpa [List.Nodup, List.pairwise_reverse, ne_comm] using nodup) (retains_solution (by simp) rootSat)
  simp only [List.append_nil] at solved
  have empty := key_empty_of_covered_solution
    (fun c hc l hl => List.mem_reverse.mpr (covers c hc l hl)) solved
  unfold recover recoverTrace
  cases found : ((run f [] (retain f [] [[]]) order).1.find?
      (fun s => (key f order.reverse s).isEmpty)) with
  | none =>
    have fail := List.find?_eq_none.mp found t ht
    simp [empty] at fail
  | some s => exact ⟨readback s, by simp⟩

private theorem children_length (v : Nat) (ts : List Trace) :
    (children v ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [children, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem run_bound (f : CNF) (rest assigned : List Nat) (ts : List Trace) (b : Nat)
    (live : ∀ t ∈ ts, [] ∉ key f assigned t)
    (distinct : (ts.map (key f assigned)).Nodup)
    (width : ∀ taken v tail, rest = taken ++ v :: tail →
      ∃ bag : List Nat, bag.length ≤ b ∧
        ∀ x, boundary f (mask (taken.reverse ++ assigned)) x → x ∈ bag) :
    (run f assigned ts rest).2 ≤ 2 * rest.length * 2 ^ b := by
  induction rest generalizing assigned ts with
  | nil => simp [run]
  | cons v rest ih =>
    obtain ⟨bag, size, covers⟩ := width [] v rest rfl
    have cap : ts.length ≤ 2 ^ b := by
      have frontier := TaskBound.frontier_length_le f (mask assigned) bag
        (ts.map readback) (by simpa using covers) (by
          intro a ha
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
          exact live_of_no_empty (live t ht)) (by
          rw [List.map_map]
          exact distinct)
      exact (by simpa using Nat.le_trans frontier (Nat.pow_le_pow_right (by decide) size))
    have props := retain_properties f (v :: assigned) (children v ts)
    have sub := ih (v :: assigned) (retain f (v :: assigned) (children v ts))
      props.1 props.2 (by
        intro taken x tail eq
        simpa [List.reverse_cons, List.append_assoc] using
          width (v :: taken) x tail (congrArg (List.cons v) eq))
    simp only [run, children_length, List.length_cons]
    calc
      _ ≤ 2 * 2 ^ b + 2 * rest.length * 2 ^ b :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 cap) sub
      _ = _ := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_comm]

/-- The search counts the root and all generated children, including those discarded. -/
theorem recover_task_bound (f : CNF) (order : List Nat) (b : Nat)
    (width : ∀ taken v tail, order = taken ++ v :: tail →
      ∃ bag : List Nat, bag.length ≤ b ∧
        ∀ x, boundary f (mask taken) x → x ∈ bag) :
    1 + (run f [] (retain f [] [[]]) order).2 ≤ 1 + 2 * order.length * 2 ^ b := by
  have props := retain_properties f [] [[]]
  apply Nat.add_le_add_left
  apply run_bound f order [] _ b props.1 props.2
  intro taken v tail eq
  obtain ⟨bag, size, covers⟩ := width taken v tail eq
  have same : mask taken.reverse = mask taken := by
    funext x
    simp [mask]
  exact ⟨bag, size, by simpa [same] using covers⟩

private theorem run_trace_length (f : CNF) (rest assigned : List Nat)
    (ts : List Trace) (lengths : ∀ t ∈ ts, t.length = assigned.length) :
    ∀ t ∈ (run f assigned ts rest).1, t.length = rest.length + assigned.length := by
  induction rest generalizing assigned ts with
  | nil => simpa [run] using lengths
  | cons v rest ih =>
    intro t ht
    have h := ih (v :: assigned) (retain f (v :: assigned) (children v ts)) (by
      intro s hs
      have child := retain_subset f (v :: assigned) (children v ts) hs
      obtain ⟨parent, hp, hs⟩ := List.mem_flatMap.mp child
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [lengths parent hp]) t ht
    simp only [List.length_cons] at h ⊢
    omega

/-- The returned trace records exactly one bit for each variable in the order. -/
theorem recover_trace_length {f : CNF} {order : List Nat} {t : Trace}
    (h : recoverTrace f order = some t) : t.length = order.length := by
  have mem : t ∈ (run f [] (retain f [] [[]]) order).1 := List.mem_of_find?_eq_some h
  simpa using run_trace_length f order [] (retain f [] [[]]) (by
    intro s hs
    have root := retain_subset f [] [[]] hs
    simp at root
    simp [root]) t mem

#print axioms recover_trace_length
#print axioms recover_sound
#print axioms recover_complete
#print axioms recover_task_bound

end SatBoundary.WitnessRecovery
