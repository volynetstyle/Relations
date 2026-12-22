import Relations.Horizon

namespace Relations

namespace Loss

theorem le_trans {x y z : Loss} (h : x.le y) (k : y.le z) : x.le z := by
  simp [le] at *
  omega

theorem le_dom {x y z : Loss} (h : x.le y) (k : y.dominates z) : x.dominates z := by
  simp [dominates, le] at *
  omega

/-- Finite descent by Pareto comparisons alone. -/
theorem cover {xs : List Loss} {x : Loss} (hx : x ∈ xs) :
    ∃ y ∈ xs, y.le x ∧ ∀ z ∈ xs, z.dominates y = false := by
  induction xs generalizing x with
  | nil => simp at hx
  | cons a xs ih =>
    have candidate : ∃ y ∈ a :: xs, y.le x ∧ ∀ z ∈ xs, z.dominates y = false := by
      by_cases h : ∃ z ∈ xs, z.dominates x = true
      · obtain ⟨z, hz, hzx⟩ := h
        obtain ⟨y, hy, hyz, minimal⟩ := ih hz
        exact ⟨y, List.mem_cons_of_mem _ hy,
          le_trans hyz (Bool.and_eq_true_iff.mp hzx).1, minimal⟩
      · exact ⟨x, hx, le_self _, by simpa using h⟩
    obtain ⟨y, hy, hyx, minimal⟩ := candidate
    by_cases ha : a.dominates y = true
    · refine ⟨a, by simp, le_trans (Bool.and_eq_true_iff.mp ha).1 hyx, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [dominates]
      · cases e : b.dominates a
        · rfl
        · exact absurd (le_dom (Bool.and_eq_true_iff.mp e).1 ha) (by simp [minimal b hb])
    · exact ⟨y, hy, hyx, by simpa [ha] using minimal⟩

end Loss

/-- States may encode the entire history. The menu contains exactly the
    voluntary alternatives without unsupported claims. A terminal state can offer
    a zero-cost idle move. -/
structure System (S A : Type) where
  menu : S → List A
  cost : S → A → Loss
  next : S → A → S
  live : ∀ s, menu s ≠ []

namespace System
variable {S A : Type} (g : System S A)

def totals (s : S) : Nat → List Loss
  | 0 => [⟨0, 0, 0⟩]
  | n + 1 => (g.menu s).flatMap fun a =>
      ((totals (g.next s a) n).map (g.cost s a).plus)

theorem mem_step (s : S) (n : Nat) (x : Loss) :
    x ∈ g.totals s (n+1) ↔ ∃ a ∈ g.menu s, ∃ y ∈ g.totals (g.next s a) n,
      (g.cost s a).plus y = x := by
  simp [totals]

def Efficient (s : S) (n : Nat) (x : Loss) : Prop :=
  x ∈ g.totals s n ∧ ∀ y ∈ g.totals s n, y.dominates x = false

def Local (s : S) (a : A) : Prop :=
  a ∈ g.menu s ∧ ∀ b ∈ g.menu s, (g.cost s b).dominates (g.cost s a) = false

def Greedy (s : S) : Nat → Loss → Prop
  | 0, x => x = ⟨0,0,0⟩
  | n+1, x => ∃ a, g.Local s a ∧ ∃ y, Greedy (g.next s a) n y ∧
      (g.cost s a).plus y = x

theorem greedy_mem {s : S} {n : Nat} {x : Loss} (h : g.Greedy s n x) :
    x ∈ g.totals s n := by
  induction n generalizing s x with
  | zero => simpa [totals, Greedy] using h
  | succ n ih =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    exact (g.mem_step _ _ _).mpr ⟨a, ha.1, y, ih hy, rfl⟩

/-- Full information, deterministic transitions, fixed finite horizon.
    A plan is a sequence of menu choices, so it cannot violate the constraints. -/
noncomputable def run (s : S) : List A → Option Loss
  | [] => some ⟨0,0,0⟩
  | a :: as => open Classical in
    if a ∈ g.menu s then (run (g.next s a) as).map (g.cost s a).plus else none

theorem realize {s : S} {n : Nat} {x : Loss} (h : x ∈ g.totals s n) :
    ∃ plan : List A, plan.length = n ∧ g.run s plan = some x := by
  induction n generalizing s x with
  | zero =>
    simp [totals] at h
    exact ⟨[], rfl, by simp [run, h]⟩
  | succ n ih =>
    obtain ⟨a, ha, y, hy, rfl⟩ := (g.mem_step _ _ _).mp h
    obtain ⟨as, len, ok⟩ := ih hy
    exact ⟨a :: as, by simp [len], by simp [run, ha, ok]⟩

theorem full_information (s : S) (n : Nat) :
    ∃ (plan : List A) (x : Loss), plan.length = n ∧ g.run s plan = some x ∧ g.Efficient s n x := by
  have nonempty : ∃ x, x ∈ g.totals s n := by
    induction n generalizing s with
    | zero => exact ⟨_, List.mem_cons_self⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (g.menu s) (g.live s)
      obtain ⟨x, hx⟩ := ih (g.next s a)
      exact ⟨_, (g.mem_step _ _ _).mpr ⟨a, ha, x, hx, rfl⟩⟩
  obtain ⟨_, hx⟩ := nonempty
  obtain ⟨y, hy, _, minimal⟩ := Loss.cover hx
  obtain ⟨plan, len, ok⟩ := g.realize hy
  exact ⟨plan, y, len, ok, hy, minimal⟩

/-- Only efficient continuations of competing branches need checking. -/
def Compatible : Prop :=
  ∀ s a, g.Local s a → ∀ n x, g.Greedy (g.next s a) n x →
    ∀ b ∈ g.menu s, ∀ y, g.Efficient (g.next s b) n y →
      ((g.cost s b).plus y).dominates ((g.cost s a).plus x) = false

def Composes : Prop := ∀ s n x, g.Greedy s n x → g.Efficient s n x

theorem composition_iff : g.Composes ↔ g.Compatible := by
  constructor
  · intro h s a ha n x hx b hb y hy
    exact (h s (n+1) _ ⟨a, ha, x, hx, rfl⟩).2 _
      ((g.mem_step _ _ _).mpr ⟨b, hb, y, hy.1, rfl⟩)
  · intro h s n x hx
    refine ⟨g.greedy_mem hx, ?_⟩
    cases n with
    | zero => simp [Greedy] at hx; simp [totals, hx, Loss.dominates]
    | succ n =>
      obtain ⟨a, ha, u, hu, rfl⟩ := hx
      intro z hz
      obtain ⟨b, hb, v, hv, rfl⟩ := (g.mem_step _ _ _).mp hz
      obtain ⟨y, hy, le, opt⟩ := Loss.cover hv
      have minimal := h s a ha n u hu b hb y ⟨hy, opt⟩
      have hle : ((g.cost s b).plus y).le ((g.cost s b).plus v) := by
        simpa [Loss.plus, Loss.le] using le
      cases e : ((g.cost s b).plus v).dominates ((g.cost s a).plus u)
      · rfl
      · exact absurd (Loss.le_dom hle e) (by simp [minimal])

/-- A simulation lets the left state match each move on the right at
    no greater cost and preserves this ability after the move. -/
def Simulation (R : S → S → Prop) : Prop :=
  ∀ u v, R u v → ∀ b ∈ g.menu v, ∃ a ∈ g.menu u,
    (g.cost u a).le (g.cost v b) ∧ R (g.next u a) (g.next v b)

theorem simulate {R : S → S → Prop} (sim : g.Simulation R) {u v : S} (h : R u v)
    {n : Nat} {y : Loss} (hy : y ∈ g.totals v n) :
    ∃ x ∈ g.totals u n, x.le y := by
  induction n generalizing u v y with
  | zero => exact ⟨y, hy, Loss.le_self _⟩
  | succ n ih =>
    obtain ⟨b, hb, z, hz, rfl⟩ := (g.mem_step _ _ _).mp hy
    obtain ⟨a, ha, cost, step⟩ := sim _ _ h b hb
    obtain ⟨x, hx, le⟩ := ih step hz
    refine ⟨(g.cost u a).plus x, (g.mem_step _ _ _).mpr ⟨a, ha, x, hx, rfl⟩, ?_⟩
    simp [Loss.le] at cost le ⊢
    simp only [Loss.plus]
    omega

theorem composes_of_simulation {R : S → S → Prop} (sim : g.Simulation R)
    (safe : ∀ s a, g.Local s a → ∀ b ∈ g.menu s,
      (g.cost s a).le (g.cost s b) ∧ R (g.next s a) (g.next s b)) :
    g.Composes := by
  intro s n x hx
  induction n generalizing s x with
  | zero => simp [Greedy] at hx; simp [Efficient, totals, hx, Loss.dominates]
  | succ n ih =>
    refine ⟨g.greedy_mem hx, ?_⟩
    obtain ⟨a, ha, z, hz, rfl⟩ := hx
    intro y hy
    obtain ⟨b, hb, w, hw, rfl⟩ := (g.mem_step _ _ _).mp hy
    obtain ⟨cost, related⟩ := safe _ _ ha b hb
    obtain ⟨v, hv, le⟩ := g.simulate sim related hw
    have opt := (ih _ _ hz).2 _ hv
    simp [Loss.le, Loss.dominates] at cost le opt ⊢
    simp only [Loss.plus]
    omega

end System

/-- The original history-dependent model is an instance of the abstract system. -/
def interaction (world : Transition) : System State Votes where
  menu := State.voluntaryVotes
  cost := State.loss
  next s := s.step world
  live s := List.ne_nil_of_mem ((s.mem_voluntary no).mpr s.can_decline)

theorem interaction_totals (world : Transition) (s : State) (n : Nat) :
    (interaction world).totals s n = s.totals world n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [System.totals, State.totals, ih]; rfl

namespace Stationary
inductive Move where | left | middle | right
open Move

def game : System Unit Move where
  menu _ := [left, middle, right]
  cost _ a := match a with
    | left => ⟨0,3,0⟩
    | middle => ⟨2,2,0⟩
    | right => ⟨3,0,0⟩
  next _ _ := ()
  live _ := by simp

theorem middle_local : game.Local () middle := by
  simp [System.Local, game]
  decide

theorem stationary_failure : ¬ game.Composes := by
  intro h
  have mid : game.Greedy () 2 ⟨4,4,0⟩ :=
    ⟨middle, middle_local, ⟨2,2,0⟩, ⟨middle, middle_local, ⟨0,0,0⟩, rfl, rfl⟩, rfl⟩
  have better : Loss.mk 3 3 0 ∈ game.totals () 2 := by decide
  have impossible := (h _ _ _ mid).2 _ better
  contradiction

end Stationary

namespace Unknown

/-- Both systems have the same initial state, menu and costs. The unknown
    transition parameter decides which action preserves the resource. -/
def game (parameter : Bool) : System (Option Bool) Bool where
  menu _ := [false,true]
  cost s _ := if s = some false then ⟨1,1,0⟩ else ⟨0,0,0⟩
  next _ a := some (a == parameter)
  live _ := by simp

def viable (a parameter : Bool) : Prop :=
  let g := game parameter
  ∃ y ∈ g.totals (g.next none a) 1, g.Efficient none 2 ((g.cost none a).plus y)

theorem viable_iff (a parameter : Bool) : viable a parameter ↔ a = parameter := by
  cases a <;> cases parameter <;>
    simp [viable, game, System.Efficient, System.totals, Loss.plus, Loss.dominates, Loss.le]

/-- A common first move is impossible even allowing an omniscient continuation. -/
theorem no_online_guarantee : ¬ ∃ a, ∀ parameter, viable a parameter := by
  rintro ⟨a, h⟩
  have eq := ((viable_iff a false).mp (h false)).symm.trans ((viable_iff a true).mp (h true))
  contradiction

end Unknown
end Relations
