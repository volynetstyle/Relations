import Relations.Pareto

/-! Static decision-complete observations. All experiments are total, repeatable
and independent of their order. Costs here are for installing a fixed suite. -/
namespace Relations.Basis

structure Problem (S A Q : Type) where
  states : List S
  actions : List A
  ok : S → A → Bool
  read : S → Q → Bool
  price : Q → Loss

namespace Problem
variable {S A Q : Type} (g : Problem S A Q)

def signature (qs : List Q) (s : S) : List Bool := qs.map (g.read s)

def cell (qs : List Q) (o : List Bool) : List S :=
  g.states.filter fun s => g.signature qs s == o

def common (e : List S) : List A :=
  g.actions.filter fun a => e.all (g.ok · a)

def complete (qs : List Q) : Bool :=
  g.states.all fun s => !(g.common (g.cell qs (g.signature qs s))).isEmpty

/-- Partial away from reachable signatures. Every actual state must receive a decision. -/
def Correct (qs : List Q) (policy : List Bool → Option A) : Prop :=
  ∀ s ∈ g.states, ∃ a ∈ g.actions, policy (g.signature qs s) = some a ∧ g.ok s a = true

def policy (qs : List Q) (o : List Bool) : Option A := (g.common (g.cell qs o)).head?

theorem cell_iff (qs : List Q) (o : List Bool) (s : S) :
    s ∈ g.cell qs o ↔ s ∈ g.states ∧ g.signature qs s = o := by simp [cell]

theorem common_iff (e : List S) (a : A) :
    a ∈ g.common e ↔ a ∈ g.actions ∧ ∀ s ∈ e, g.ok s a = true := by simp [common]

theorem complete_iff (qs : List Q) :
    g.complete qs = true ↔ ∀ s ∈ g.states, g.common (g.cell qs (g.signature qs s)) ≠ [] := by
  simp [complete]

theorem policy_correct {qs : List Q} (h : g.complete qs) : g.Correct qs (g.policy qs) := by
  intro s hs
  have ne := (g.complete_iff qs).mp h s hs
  cases e : g.common (g.cell qs (g.signature qs s)) with
  | nil => contradiction
  | cons a tail =>
    have mem := (g.common_iff (g.cell qs (g.signature qs s)) a).mp (by simp [e])
    exact ⟨a, mem.1, by simp [policy, e], mem.2 s ((g.cell_iff _ _ _).mpr ⟨hs,rfl⟩)⟩

theorem decision_iff (qs : List Q) :
    g.complete qs = true ↔ ∃ policy, g.Correct qs policy := by
  refine ⟨fun h => ⟨_, g.policy_correct h⟩, ?_⟩
  rintro ⟨p,hp⟩
  apply (g.complete_iff _).mpr
  intro s hs
  obtain ⟨a, ha, eq, _⟩ := hp s hs
  apply List.ne_nil_of_mem (a := a)
  refine (g.common_iff _ _).mpr ⟨ha, ?_⟩
  intro t ht
  obtain ⟨mem,same⟩ := (g.cell_iff _ _ _).mp ht
  obtain ⟨b,_,other,ok⟩ := hp t mem
  rw [same,eq] at other
  exact (Option.some.inj other).symm ▸ ok

/-- Uniformity of an edge under the currently selected tests. -/
def Uniform (e : List S) (qs : List Q) : Prop :=
  ∀ s ∈ e, ∀ t ∈ e, g.signature qs s = g.signature qs t

def Conflict (e : List S) : Prop := e ≠ [] ∧ e ⊆ g.states ∧ g.common e = []

def Splits (e : List S) (q : Q) : Prop :=
  ∃ s ∈ e, ∃ t ∈ e, g.read s q ≠ g.read t q

theorem same_iff (s t : S) (qs : List Q) :
    g.signature qs s = g.signature qs t ↔ ∀ q ∈ qs, g.read s q = g.read t q := by
  exact List.map_eq_map_iff

/-- The obstruction hypergraph has one edge for every incompatible family.
    A basis must hit every edge by a nonconstant test on that edge. -/
theorem hitting_iff (qs : List Q) :
    g.complete qs = true ↔ ∀ e, g.Conflict e → ∃ q ∈ qs, g.Splits e q := by
  rw [complete_iff]
  constructor
  · intro h e he
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil e he.1
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (h s (he.2.1 hs))
    obtain ⟨available,ok⟩ := (g.common_iff _ _).mp ha
    refine Classical.byContradiction fun fail => ?_
    refine List.ne_nil_of_mem (a := a) ?_ he.2.2
    refine (g.common_iff _ _).mpr ⟨available, fun t ht => ok t ?_⟩
    refine (g.cell_iff _ _ _).mpr ⟨he.2.1 ht, (g.same_iff _ _ _).mpr ?_⟩
    intro q hq
    exact Classical.byContradiction fun neq => fail ⟨q,hq,t,ht,s,hs,neq⟩
  · intro h s hs bad
    let e := g.cell qs (g.signature qs s)
    have mem : s ∈ e := (g.cell_iff _ _ _).mpr ⟨hs,rfl⟩
    have sub : e ⊆ g.states := fun _ ht => ((g.cell_iff _ _ _).mp ht).1
    obtain ⟨q,hq,t,ht,u,hu,neq⟩ := h e ⟨List.ne_nil_of_mem mem,sub,bad⟩
    have eq := ((g.cell_iff _ _ _).mp ht).2.trans ((g.cell_iff _ _ _).mp hu).2.symm
    exact neq ((g.same_iff _ _ _).mp eq q hq)

/-- Column compression preserves sufficiency when every old probe's
    distinctions survive in some retained probe. Complementary bits work too. -/
theorem replace_probes {qs more : List Q}
    (cover : ∀ q ∈ qs, ∃ r ∈ more,
      ∀ s ∈ g.states, ∀ t ∈ g.states, g.read s q ≠ g.read t q → g.read s r ≠ g.read t r)
    (h : g.complete qs) : g.complete more := by
  apply (g.hitting_iff _).mpr
  intro e he
  obtain ⟨q,hq,s,hs,t,ht,diff⟩ := (g.hitting_iff _).mp h e he
  obtain ⟨r,hr,rel⟩ := cover q hq
  exact ⟨r,hr,s,hs,t,ht,rel s (he.2.1 hs) t (he.2.1 ht) diff⟩

theorem monotone {qs more : List Q} (sub : qs ⊆ more) (h : g.complete qs) :
    g.complete more :=
  g.replace_probes (fun q hq => ⟨q, sub hq, fun _ _ _ _ diff => diff⟩) h

theorem must_split {active added : List Q} {e : List S}
    (bad : g.Conflict e) (same : g.Uniform e active)
    (h : g.complete (active ++ added)) : ∃ q ∈ added, g.Splits e q := by
  obtain ⟨q,hq,split⟩ := (g.hitting_iff _).mp h e bad
  rcases List.mem_append.mp hq with old | new
  · obtain ⟨s,hs,t,ht,neq⟩ := split
    exact (neq ((g.same_iff _ _ _).mp (same s hs t ht) q old)).elim
  · exact ⟨q,new,split⟩

def cells (qs : List Q) : List (List S) :=
  ((g.states.map (g.signature qs)).eraseDups).map (g.cell qs)

def separates (e : List S) (q : Q) : Bool :=
  e.any fun s => e.any fun t => g.read s q != g.read t q

theorem separates_iff (e : List S) (q : Q) : g.separates e q ↔ g.Splits e q := by
  simp [separates, Splits, List.any_eq_true]

def witnesses (e : List S) (pool : List Q) : List Q :=
  let tests := pool.filter (g.separates e)
  tests.filter fun q => !tests.any fun r => (g.price r).dominates (g.price q)

theorem witnesses_iff (e : List S) (pool : List Q) (q : Q) :
    q ∈ g.witnesses e pool ↔ (q ∈ pool ∧ g.Splits e q) ∧
      ∀ r ∈ pool, g.Splits e r → (g.price r).dominates (g.price q) = false := by
  simp [witnesses, List.any_eq_false, separates_iff]
  grind

def incompatible (e : List S) : Bool := !e.isEmpty && (g.common e).isEmpty

/-- Delete superfluous states without restoring feasibility. -/
def shrink [DecidableEq S] (e : List S) : List S :=
  e.foldl (fun xs s => if g.incompatible (xs.erase s) then xs.erase s else xs) e

theorem shrink_spec [DecidableEq S] {e : List S} (h : g.incompatible e) :
    g.shrink e ⊆ e ∧ g.incompatible (g.shrink e) := by
  let f := fun (xs : List S) s => if g.incompatible (xs.erase s) then xs.erase s else xs
  have inv (steps xs : List S) (sub : xs ⊆ e) (ok : g.incompatible xs) :
      steps.foldl f xs ⊆ e ∧ g.incompatible (steps.foldl f xs) := by
    induction steps generalizing xs with
    | nil => exact ⟨sub,ok⟩
    | cons s rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · unfold f; split
        · exact List.Subset.trans List.erase_subset sub
        · exact sub
      · unfold f; split <;> assumption
  exact inv e e (List.Subset.refl _) h

/-- Prefer an intrinsically impossible state, then a pair anywhere in the
    partition, then a higher-order obstruction. Never assume pairwise Helly. -/
def obstruction [DecidableEq S] (qs : List Q) : Option (List S) := do
  let bad := (g.cells qs).filter g.incompatible
  let first ← bad.head?
  let small := (bad.flatten.map fun s => [s]) ++
    bad.flatMap (fun e => e.flatMap fun s => e.map fun t => [s,t])
  return (small.find? g.incompatible).getD (g.shrink first)

theorem obstruction_sound [DecidableEq S] {qs : List Q} {e : List S}
    (found : g.obstruction qs = some e) : g.Conflict e ∧ g.Uniform e qs := by
  let bad := (g.cells qs).filter g.incompatible
  let small := (bad.flatten.map fun s => [s]) ++
    bad.flatMap (fun c => c.flatMap fun s => c.map fun t => [s,t])
  have inside : (∃ c ∈ bad, e ⊆ c) ∧ g.incompatible e := by
    change (bad.head?.bind fun first =>
      some ((small.find? g.incompatible).getD (g.shrink first))) = some e at found
    cases head : bad.head? with
    | none => simp [head] at found
    | some first =>
      have hf : first ∈ bad := by
        obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp head
        simp [eq]
      cases pick : small.find? g.incompatible with
      | none =>
        simp [head,pick] at found
        obtain ⟨sub,ok⟩ := g.shrink_spec (List.mem_filter.mp hf).2
        exact found ▸ And.intro (Exists.intro first (And.intro hf sub)) ok
      | some edge =>
        simp [head,pick] at found
        subst e
        refine ⟨?_, List.find?_some pick⟩
        rcases List.mem_append.mp (List.mem_of_find?_eq_some pick) with one | two
        · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp one
          obtain ⟨c,hc,mem⟩ := List.mem_flatten.mp hs
          exact ⟨c,hc,by simp [mem]⟩
        · obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp two
          obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
          exact ⟨c,hc,by simp [hs,ht]⟩
  obtain ⟨⟨c,hc,sub⟩,ok⟩ := inside
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  simp [incompatible] at ok
  have link := fun s hs => (g.cell_iff qs o s).mp (sub hs)
  exact ⟨⟨ok.1, fun s hs => (link s hs).1, ok.2⟩,
    fun s hs t ht => (link s hs).2.trans (link t ht).2.symm⟩

theorem no_obstruction [DecidableEq S] (qs : List Q) :
    g.obstruction qs = none ↔ g.complete qs = true := by
  have eq : g.obstruction qs = none ↔ (g.cells qs).filter g.incompatible = [] := by
    unfold obstruction
    cases (g.cells qs).filter g.incompatible <;> simp
  rw [eq, complete_iff]
  simp only [cells, List.filter_eq_nil_iff, List.mem_map, List.mem_eraseDups]
  constructor
  · intro h s hs
    have check := h _ ⟨_, ⟨s,hs,rfl⟩,rfl⟩
    have ne : g.cell qs (g.signature qs s) ≠ [] :=
      List.ne_nil_of_mem ((g.cell_iff _ _ _).mpr ⟨hs,rfl⟩)
    simpa [incompatible, ne] using check
  · rintro h _ ⟨_, ⟨s,hs,rfl⟩,rfl⟩
    simp [incompatible, h s hs]

end Problem
end Relations.Basis
