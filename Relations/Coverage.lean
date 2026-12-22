import Relations.Gate

namespace Relations.Gate
variable {S A Q : Type} (g : Gate S A Q)

/-- Even when no model is literally equal to a real state, conservative
    abstract states can transfer permission. All enabled observations must
    agree and the simulation must survive the transition. -/
structure Covers {R : Type} (real : Gate R A Q) (rel : S → R → Prop) : Prop where
  commit : ∀ s r, rel s r → ∀ a ∈ g.actions, g.ok s a →
    a ∈ real.actions ∧ real.ok r a
  probe : ∀ s r, rel s r → ∀ q ∈ g.probes, g.permitted s q →
    q ∈ real.probes ∧ real.permitted r q ∧
    real.read (real.step r q) q = g.read (g.step s q) q ∧
    rel (g.step s q) (real.step r q)

theorem transfer_plan {R : Type} {real : Gate R A Q} {rel : S → R → Prop}
    (sim : g.Covers real rel) {n : Nat} {p : Plan A Q} {s : S} {r : R}
    (h : rel s r) (w : g.Works s n p) : real.Works r n p := by
  induction p generalizing n s r with
  | blocked => exact w.elim
  | commit a => exact sim.commit s r h a w.1 w.2
  | probe q l t il it =>
    obtain ⟨hq, ok, obs, step⟩ := sim.probe s r h q w.2.1 w.2.2.1
    refine ⟨w.1, hq, ok, ?_⟩
    have child := w.2.2.2
    rw [obs]
    split <;> simp_all
    · exact it step child
    · exact il step child

theorem real_guarantee {R : Type} {real : Gate R A Q} {rel : S → R → Prop}
    (sim : g.Covers real rel) {B : List S} {n : Nat} {p : Plan A Q}
    (safe : g.Robust B n p) (possible : R → Prop)
    (complete : ∀ r, possible r → ∃ s ∈ B, rel s r) :
    ∀ r, possible r → real.Works r n p := by
  intro r hr
  obtain ⟨s, hs, link⟩ := complete r hr
  exact g.transfer_plan sim link (safe s hs)

variable [DecidableEq A] [DecidableEq Q]

/-- Replay a plan on a challenger. A forbidden query, an unreachable
    continuation, and a wrong terminal action are all counterexamples. -/
def passes (s : S) (n : Nat) : Plan A Q → Bool
  | .blocked => false
  | .commit a => decide (a ∈ g.actions) && g.ok s a
  | .probe q l r =>
    let t := g.step s q
    decide (0 < n) && decide (q ∈ g.probes) && g.permitted s q &&
      (if g.read t q then passes t (n-1) r else passes t (n-1) l)

theorem passes_iff (s : S) (n : Nat) (p : Plan A Q) :
    g.passes s n p = true ↔ g.Works s n p := by
  induction p generalizing s n with
  | blocked | commit => simp [passes, Works]
  | probe q l r il ir =>
    cases h : g.read (g.step s q) q <;> simp [passes, Works, h, il, ir, and_assoc]

def witness (pool : List S) (n : Nat) (p : Plan A Q) : Option S :=
  pool.find? fun s => !g.passes s n p

theorem no_witness (pool : List S) (n : Nat) (p : Plan A Q) :
    g.witness pool n p = none ↔ g.Robust pool n p := by
  simp [witness, List.find?_eq_none, passes_iff, Robust]

theorem witness_invalidates {pool : List S} {n : Nat} {p : Plan A Q} {s : S}
    (h : g.witness pool n p = some s) : s ∈ pool ∧ ¬g.Works s n p := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have bad := List.find?_some h
  intro ok
  simp [(g.passes_iff _ _ _).mpr ok] at bad

/-- A successful challenge of a certified candidate exposes a missing state. -/
theorem witness_missing {B pool : List S} {n : Nat} {p : Plan A Q} {s : S}
    (safe : g.Robust B n p) (h : g.witness pool n p = some s) : s ∉ B :=
  fun hs => (g.witness_invalidates h).2 (safe s hs)

structure Review (S A Q : Type) where
  plan : Option (Plan A Q)
  rejected : List (S × Plan A Q) := []

variable [DecidableEq S]

/-- Retry with one new counterexample at a time. Only the chosen plan
    is certified, not all other members of its provisional frontier. -/
def review (B pool : List S) (n : Nat) : Review S A Q :=
  match (g.frontier B n).head? with
  | none => { plan := none }
  | some p =>
    match _found : g.witness pool n p with
    | none => { plan := some p }
    | some s =>
      let next := review (B ++ [s]) (pool.erase s) n
      { next with rejected := (s,p) :: next.rejected }
termination_by pool.length
decreasing_by
  have mem := (g.witness_invalidates _found).1
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

/-- The finite review never authorizes an unsafe plan, and reports no plan
    only if the entire stated universe is infeasible at this horizon. -/
theorem review_correct (B pool : List S) (n : Nat) :
    match (g.review B pool n).plan with
    | some p => g.Robust (B ++ pool) n p
    | none => ¬ ∃ p, g.Robust (B ++ pool) n p := by
  fun_induction g.review B pool n with
  | case1 B pool empty =>
    rintro ⟨p, hp⟩
    have existsPlan : ∃ t, g.Robust B n t :=
      ⟨p, fun s h => hp s (List.mem_append_left _ h)⟩
    exact (g.frontier_nonempty_iff B n).mpr existsPlan (List.head?_eq_none_iff.mp empty)
  | case2 B pool p front clean =>
    have mem : p ∈ g.frontier B n := by
      obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp front
      simp [eq]
    have hb := g.sound ((g.frontier_iff _ _ _).mp mem).1
    have hc := (g.no_witness _ _ _).mp clean
    intro s hs
    exact (List.mem_append.mp hs).elim (hb s) (hc s)
  | case3 B pool p front s found next ih =>
    have mem := (g.witness_invalidates found).1
    have eq (x : S) : x ∈ B ++ [s] ++ pool.erase s ↔ x ∈ B ++ pool := by
      by_cases e : x = s
      · simp [e, mem]
      · simp [List.mem_erase_of_ne e, e]
    simpa only [Robust, eq] using ih

end Relations.Gate
