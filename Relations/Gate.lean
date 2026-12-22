import Relations.Dynamics

namespace Relations

/-- Deterministic binary probes. State can include prior answers, a resource
    budget and any irreversible changes. The sensor reads the post-probe state. -/
structure Gate (S A Q : Type) where
  actions : List A
  probes : List Q
  ok : S → A → Bool
  permitted : S → Q → Bool
  step : S → Q → S
  read : S → Q → Bool
  price : Q → Loss

inductive Plan (A Q : Type) where
  | blocked
  | commit (a : A)
  | probe (q : Q) (onFalse onTrue : Plan A Q)
  deriving Repr, DecidableEq

namespace Loss

def zero : Loss := ⟨0,0,0⟩

def worst (x y : Loss) : Loss := ⟨max x.a y.a, max x.b y.b, max x.future y.future⟩

theorem zero_le (x : Loss) : zero.le x := by simp [le, zero]

theorem branch_mono (fee : Loss) {x y u v : Loss} (h : x.le u) (k : y.le v) :
    (fee.plus (x.worst y)).le (fee.plus (u.worst v)) := by
  simp [le] at *
  simp only [plus, worst]
  omega

end Loss

namespace Gate
variable {S A Q : Type} (g : Gate S A Q)

def common (B : List S) : List A := g.actions.filter fun a => B.all (g.ok · a)

theorem certificate (B : List S) (a : A) :
    a ∈ g.common B ↔ a ∈ g.actions ∧ ∀ s ∈ B, g.ok s a = true := by
  simp [common]

/-- A certificate for an irreversible action implies the weaker certificate
    for its preview, if the domain supplies that implication in every world.
    It also remains valid after discarding impossible worlds. -/
theorem transfer {B C : List S} {a preview : A} (sub : C ⊆ B)
    (available : preview ∈ g.actions)
    (weaker : ∀ s ∈ C, g.ok s a = true → g.ok s preview = true)
    (cert : a ∈ g.common B) : preview ∈ g.common C := by
  exact (g.certificate _ _).mpr ⟨available, fun s hs =>
    weaker s hs (((g.certificate _ _).mp cert).2 s (sub hs))⟩

def enabled (B : List S) : List Q := g.probes.filter fun q => B.all (g.permitted · q)

def update (B : List S) (q : Q) (o : Bool) : List S :=
  (B.map (g.step · q)).filter fun s => g.read s q == o

/-- Independent semantics in a single true world. n counts remaining probes,
    excluding the terminal decision. An unreachable branch can be blocked. -/
def Works (s : S) (n : Nat) : Plan A Q → Prop
  | .blocked => False
  | .commit a => a ∈ g.actions ∧ g.ok s a = true
  | .probe q l r =>
    let t := g.step s q
    0 < n ∧ q ∈ g.probes ∧ g.permitted s q = true ∧
      (if g.read t q then Works t (n-1) r else Works t (n-1) l)

def Robust (B : List S) (n : Nat) (p : Plan A Q) := ∀ s ∈ B, g.Works s n p

def Feasible (B : List S) := g.common B ≠ []

/-- A pure refinement leaves the worlds fixed. Otherwise feasibility could
    come from changing the decision problem rather than from information. -/
def Informative (B : List S) (q : Q) :=
  ¬ g.Feasible B ∧ q ∈ g.enabled B ∧
    (∀ s ∈ B, g.step s q = s) ∧
    ∀ o, g.update B q o ≠ [] → g.Feasible (g.update B q o)

theorem commit_iff (B : List S) (n : Nat) (a : A) :
    g.Robust B n (.commit a) ↔ B = [] ∨ a ∈ g.common B := by
  cases B <;> simp [Robust, Works, common] <;> grind

/-- The same continuation must work for every state in an observation cell. -/
theorem probe_iff {B : List S} (ne : B ≠ []) (n : Nat) (q : Q) (l r : Plan A Q) :
    g.Robust B (n+1) (.probe q l r) ↔ q ∈ g.enabled B ∧
      g.Robust (g.update B q false) n l ∧ g.Robust (g.update B q true) n r := by
  simp only [Robust, Works, enabled, update, List.mem_filter, List.mem_map,
    List.all_eq_true, beq_iff_eq, Nat.add_sub_cancel]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil B ne
    refine ⟨⟨(h s hs).2.1, fun t ht => (h t ht).2.2.1⟩, ?_, ?_⟩
    · rintro _ ⟨⟨t, ht, rfl⟩, flag⟩
      simpa [flag] using (h t ht).2.2.2
    · rintro _ ⟨⟨t, ht, rfl⟩, flag⟩
      simpa [flag] using (h t ht).2.2.2
  · rintro ⟨⟨hq, ok⟩, hl, hr⟩ s hs
    refine ⟨Nat.succ_pos _, hq, ok s hs, ?_⟩
    cases h : g.read (g.step s q) q
    · exact hl _ ⟨⟨s, hs, rfl⟩, h⟩
    · exact hr _ ⟨⟨s, hs, rfl⟩, h⟩

/-- Componentwise worst-case cost over reachable branches, excluding the commit.
    Different coordinates may attain their maxima in different worlds. -/
def cost (B : List S) : Plan A Q → Loss
  | .blocked | .commit _ => .zero
  | .probe q l r => if B.isEmpty then .zero else
      (g.price q).plus ((cost (g.update B q false) l).worst (cost (g.update B q true) r))

/-- Stop as soon as a common action exists. Empty cells need no continuation. -/
def search (B : List S) (n : Nat) : List (Plan A Q) :=
  if B.isEmpty then [.blocked]
  else if !(g.common B).isEmpty then (g.common B).map Plan.commit
  else match n with
    | 0 => []
    | m+1 => (g.enabled B).flatMap fun q =>
      (search (g.update B q false) m).flatMap fun l =>
        (search (g.update B q true) m).map (Plan.probe q l)

theorem sound {B : List S} {n : Nat} {p : Plan A Q} (h : p ∈ g.search B n) :
    g.Robust B n p := by
  induction n generalizing B p
  all_goals
    by_cases ne : B = []
    · simp [ne, Robust]
    by_cases empty : g.common B = []
    · simp [search, ne, empty] at h
      all_goals
        obtain ⟨q, hq, l, hl, r, hr, rfl⟩ := h
        apply (g.probe_iff ne _ _ _ _).mpr
        exact ⟨hq, by solve_by_elim, by solve_by_elim⟩
    · simp [search, ne, empty] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact (g.commit_iff _ _ _).mpr (.inr ha)

/-- Early commitment can remove strategies but never loses a better budget. -/
theorem cover {B : List S} {n : Nat} {p : Plan A Q} (h : g.Robust B n p) :
    ∃ t ∈ g.search B n, (g.cost B t).le (g.cost B p) := by
  induction n generalizing B p
  all_goals
    by_cases ne : B = []
    · exact ⟨.blocked, by simp [search, ne], Loss.zero_le _⟩
    by_cases empty : g.common B = []
    case neg =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ empty
      exact ⟨.commit a, by simp [search, ne, empty, ha], Loss.zero_le _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ ne
    cases p
    case blocked => exact (h s hs).elim
    case commit => simp [g.commit_iff, empty, ne] at h
    try exact (Nat.lt_irrefl _ (h s hs).1).elim
  rename_i n ih q l r
  obtain ⟨hq, hl, hr⟩ := (g.probe_iff ne n q l r).mp h
  obtain ⟨x, hx, lx⟩ := ih hl
  obtain ⟨y, hy, ly⟩ := ih hr
  refine ⟨.probe q x y, ?_, ?_⟩
  · simp [search, ne, empty]
    exact ⟨q, hq, x, hx, y, hy, rfl, rfl, rfl⟩
  · simpa [cost, ne] using Loss.branch_mono (g.price q) lx ly

theorem search_iff (B : List S) (n : Nat) :
    g.search B n ≠ [] ↔ ∃ p, ∀ s ∈ B, g.Works s n p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨p, g.sound hp⟩
  · rintro ⟨p, h⟩
    obtain ⟨_, ht, _⟩ := g.cover (p := p) (B := B) (n := n) h
    exact List.ne_nil_of_mem ht

/-- Preserve plans, including alternative implementations with equal prices. -/
def frontier (B : List S) (n : Nat) : List (Plan A Q) :=
  let plans := g.search B n
  plans.filter fun p => !plans.any fun t => (g.cost B t).dominates (g.cost B p)

def budgets (B : List S) (n : Nat) := ((g.frontier B n).map (g.cost B)).eraseDups

theorem frontier_iff (B : List S) (n : Nat) (p : Plan A Q) :
    p ∈ g.frontier B n ↔ p ∈ g.search B n ∧
      ∀ t, g.Robust B n t → (g.cost B t).dominates (g.cost B p) = false := by
  simp only [frontier, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨hp, minimal⟩
    refine ⟨hp, fun t ht => ?_⟩
    obtain ⟨x, hx, le⟩ := g.cover ht
    cases e : (g.cost B t).dominates (g.cost B p)
    · rfl
    · exact (minimal x hx (Loss.le_dom le e)).elim
  · rintro ⟨hp, minimal⟩
    exact ⟨hp, fun x hx => by simp [minimal x (g.sound hx)]⟩

theorem budgets_iff (B : List S) (n : Nat) (c : Loss) :
    c ∈ g.budgets B n ↔ (∃ p, g.Robust B n p ∧ g.cost B p = c) ∧
      ∀ t, g.Robust B n t → (g.cost B t).dominates c = false := by
  simp only [budgets, List.mem_eraseDups, List.mem_map, frontier_iff]
  constructor
  · rintro ⟨p, ⟨hp, minimal⟩, rfl⟩
    exact ⟨⟨p, g.sound hp, rfl⟩, minimal⟩
  · rintro ⟨⟨p, hp, rfl⟩, minimal⟩
    obtain ⟨x, hx, le⟩ := g.cover hp
    have eq : g.cost B x = g.cost B p := by
      have h := minimal x (g.sound hx)
      simp [Loss.dominates, Loss.le] at le h
      cases ex : g.cost B x
      cases ep : g.cost B p
      simp [ex, ep] at le h ⊢
      omega
    exact ⟨x, ⟨hx, by rw [eq]; exact minimal⟩, eq⟩

theorem frontier_nonempty_iff (B : List S) (n : Nat) :
    g.frontier B n ≠ [] ↔ ∃ p, g.Robust B n p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨p, g.sound ((g.frontier_iff _ _ _).mp hp).1⟩
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx, _⟩ := g.cover hp
    obtain ⟨c, hc, _, minimal⟩ := Loss.cover (List.mem_map_of_mem (f := g.cost B) hx)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    apply List.ne_nil_of_mem (a := y)
    simp only [frontier, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
    exact ⟨hy, fun t ht => by simp [minimal _ (List.mem_map_of_mem ht)]⟩

end Gate
end Relations
