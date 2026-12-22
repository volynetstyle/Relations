import Relations.Basis

namespace Relations.Basis.Problem
variable {S A Q : Type} (g : Problem S A Q)

def cost : List Q → Loss
  | [] => ⟨0,0,0⟩
  | q :: qs => (g.price q).plus (cost qs)

theorem cost_mono {xs ys : List Q} (sub : xs.Sublist ys) : (g.cost xs).le (g.cost ys) := by
  induction sub with
  | slnil => simp
  | cons q _ ih =>
    simp [Loss.le] at ih ⊢
    simp only [cost, Loss.plus]
    omega
  | cons_cons q _ ih =>
    simp [Loss.le] at ih ⊢
    simp only [cost, Loss.plus]
    omega

/-- Fixed suite search. Discard an entire branch when all remaining probes
    together cannot repair it. Stop early on a complete prefix. -/
def search (active : List Q) : List Q → List (List Q)
  | [] => if g.complete active then [[]] else []
  | q :: tail =>
    if g.complete active then [[]]
    else if g.complete (active ++ q :: tail) then
      search active tail ++ (search (active ++ [q]) tail).map (q :: ·)
    else []

def Valid (active pool added : List Q) : Prop :=
  added.Sublist pool ∧ g.complete (active ++ added)

theorem sound {active pool added : List Q} (h : added ∈ g.search active pool) :
    g.Valid active pool added := by
  induction pool generalizing active added with
  | nil =>
    simp only [search] at h
    split at h <;> simp_all [Valid]
  | cons q tail ih =>
    simp only [search] at h
    split at h
    · simp_all [Valid]
    split at h
    · rcases List.mem_append.mp h with left | right
      · exact ⟨(ih left).1.cons q, (ih left).2⟩
      · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp right
        exact ⟨(ih hx).1.cons_cons q, by simpa using (ih hx).2⟩
    · contradiction

theorem cover {active pool added : List Q} (h : g.Valid active pool added) :
    ∃ xs ∈ g.search active pool, xs.Sublist added := by
  induction pool generalizing active added with
  | nil =>
    simp [Valid] at h
    obtain ⟨rfl, done⟩ := h
    simpa [search] using done
  | cons q tail ih =>
    by_cases done : g.complete active = true
    · exact ⟨[], by simp [search, done], by simp⟩
    have all := g.monotone ((List.Sublist.refl active).append h.1).subset h.2
    rw [search, ite_eq_right done, ite_eq_left all]
    rcases List.sublist_cons_iff.mp h.1 with skip | take
    · obtain ⟨xs, hx, sub⟩ := ih (active := active) (added := added) ⟨skip, h.2⟩
      exact ⟨xs, List.mem_append_left _ hx, sub⟩
    · obtain ⟨ys, rfl, sub⟩ := take
      obtain ⟨xs, hx, incl⟩ := ih (active := active ++ [q]) (added := ys)
        ⟨sub, by simpa using h.2⟩
      exact ⟨q :: xs, List.mem_append_right _ (List.mem_map.mpr ⟨xs,hx,rfl⟩), incl.cons_cons q⟩

/-- Keep ties between different suites, including ties at zero price, but
    exclude redundant supersets. All comparisons concern added cost only. -/
def better [DecidableEq Q] (x y : List Q) : Bool :=
  (g.cost x).dominates (g.cost y) || decide (x.Sublist y ∧ x.length < y.length)

def frontier [DecidableEq Q] (active pool : List Q) : List (List Q) :=
  let candidates := g.search active pool
  candidates.filter fun y => !candidates.any (fun x => g.better x y)

theorem better_sub [DecidableEq Q] {x y z : List Q} (sub : x.Sublist y)
    (h : g.better y z) : g.better x z := by
  simp only [better, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases h with h | h
  · left
    have le := g.cost_mono sub
    simp [Loss.dominates, Loss.le] at *
    omega
  · exact .inr ⟨sub.trans h.1, Nat.lt_of_le_of_lt sub.length_le h.2⟩

theorem frontier_iff [DecidableEq Q] (active pool ys : List Q) :
    ys ∈ g.frontier active pool ↔ g.Valid active pool ys ∧
      ∀ xs, g.Valid active pool xs → ¬g.better xs ys = true := by
  simp only [frontier, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨h, best⟩
    refine ⟨g.sound h, fun xs valid cheaper => ?_⟩
    obtain ⟨t, ht, sub⟩ := g.cover valid
    exact best t ht (g.better_sub sub cheaper)
  · rintro ⟨valid, best⟩
    obtain ⟨t, ht, sub⟩ := g.cover valid
    have eq : t = ys := by
      apply sub.eq_of_length_le
      by_cases h : t.length < ys.length
      · exact (best t (g.sound ht) (by simp [better, sub, h])).elim
      · omega
    exact ⟨eq ▸ ht, fun xs hx => best xs (g.sound hx)⟩

-- The lexicographic tuple is only a termination argument for strict descent.
-- The executable frontier does not impose this ordering on independent costs.
private theorem descend [DecidableEq Q] {active pool : List Q} (ys : List Q)
    (valid : g.Valid active pool ys) : g.frontier active pool ≠ [] := by
  by_cases h : ∃ xs, g.Valid active pool xs ∧ g.better xs ys
  · obtain ⟨xs, hx, cheaper⟩ := h
    exact descend xs hx
  · exact List.ne_nil_of_mem ((g.frontier_iff _ _ ys).mpr
      ⟨valid, fun xs hx less => h ⟨xs,hx,less⟩⟩)
termination_by ((g.cost ys).a, (g.cost ys).b, (g.cost ys).future, ys.length)
decreasing_by
  simp [better, Loss.dominates, Loss.le] at cheaper
  have c : (g.cost xs).le (g.cost ys) := by
    rcases cheaper with h | h
    · simp [Loss.le]; omega
    · exact g.cost_mono h.1
  simp [Loss.le] at c
  by_cases a : (g.cost xs).a < (g.cost ys).a
  · exact Prod.Lex.left _ _ a
  refine Prod.Lex.right' _ (by omega) ?_
  by_cases b : (g.cost xs).b < (g.cost ys).b
  · exact Prod.Lex.left _ _ b
  refine Prod.Lex.right' _ (by omega) ?_
  by_cases f : (g.cost xs).future < (g.cost ys).future
  · exact Prod.Lex.left _ _ f
  exact Prod.Lex.right' _ (by omega) (by omega)

theorem frontier_nonempty [DecidableEq Q] (active pool : List Q) :
    g.frontier active pool ≠ [] ↔ g.complete (active ++ pool) = true := by
  constructor
  · intro h
    obtain ⟨ys,hy⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨sub, done⟩ := ((g.frontier_iff _ _ _).mp hy).1
    exact g.monotone ((List.Sublist.refl active).append sub).subset done
  · exact fun h => g.descend pool ⟨List.Sublist.refl _, h⟩

end Relations.Basis.Problem
