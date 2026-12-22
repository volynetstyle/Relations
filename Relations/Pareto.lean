import Relations.Model

namespace Relations

namespace Loss

/-- Lower losses are better. No exchange rate between people is assumed. -/
def le (x y : Loss) : Bool := x.a ≤ y.a && x.b ≤ y.b && x.future ≤ y.future

def dominates (x y : Loss) : Bool := x.le y && !y.le x

/-- Savings relative to a specified alternative. Incomparable costs are not zero. -/
def saving (actual alternative : Loss) : Option Loss :=
  if alternative.le actual then
    some ⟨actual.a - alternative.a, actual.b - alternative.b,
          actual.future - alternative.future⟩
  else none

@[simp] theorem le_self (x : Loss) : x.le x = true := by simp [le]

theorem saving_exact (x y d : Loss) :
    x.saving y = some d ↔ y.plus d = x := by
  cases x
  cases y
  cases d
  simp [saving, le, plus]
  omega

/-- Adding the same history to both alternatives cannot reverse dominance. -/
theorem shared_past (x y past : Loss) :
    (x.plus past).dominates (y.plus past) = x.dominates y := by
  simp [dominates, le, plus]

def frontier (xs : List Loss) : List Loss :=
  (xs.filter fun x => !xs.any (·.dominates x)).eraseDups

end Loss

namespace State

/-- The only possible outcomes are cancellation and joint action. -/
def canAct (s : State) : Bool := s.available && s.allowed yes

def candidates (s : State) : List Loss :=
  if s.canAct then [s.outcome false, s.outcome true] else [s.outcome false]

/-- The enumerator is exact, including when yes and no have identical losses. -/
theorem candidates_iff (s : State) (x : Loss) :
    x ∈ s.candidates ↔ ∃ v, s.allowed v = true ∧ s.loss v = x := by
  constructor
  · intro h
    by_cases ha : s.canAct = true
    · simp [candidates, ha] at h
      rcases h with h | h
      · exact ⟨no, s.can_decline, by simp [loss, joint, no, h]⟩
      · obtain ⟨av, ok⟩ := Bool.and_eq_true_iff.mp ha
        exact ⟨yes, ok, by simp [loss, joint, yes, av, h]⟩
    · simp [candidates, ha] at h
      exact ⟨no, s.can_decline, by simp [loss, joint, no, h]⟩
  · rintro ⟨v, ok, rfl⟩
    unfold loss
    cases h : s.joint v with
    | false => unfold candidates; split <;> simp
    | true =>
      have hv : s.available = true ∧ v = yes := by
        cases v
        simp [joint, yes] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
      have ha : s.canAct = true := by simp [canAct, hv.1, ← hv.2, ok]
      simp [candidates, ha]

def frontier (s : State) : List Loss := Loss.frontier s.candidates

theorem frontier_iff (s : State) (x : Loss) :
    x ∈ s.frontier ↔ (∃ v, s.allowed v = true ∧ s.loss v = x) ∧
      ∀ v, s.allowed v = true → (s.loss v).dominates x = false := by
  simp only [frontier, Loss.frontier, List.mem_eraseDups, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, candidates_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun v ok => by simpa using h _ ⟨v, ok, rfl⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro _ ⟨v, ok, rfl⟩
    simpa using h v ok

/-- A least element beats or ties every candidate on every coordinate. -/
def hasBest (s : State) : Bool := s.candidates.any fun x => s.candidates.all x.le

def tradeoff (s : State) : Bool :=
  s.canAct && !(s.outcome true).le (s.outcome false) &&
    !(s.outcome false).le (s.outcome true)

theorem best_iff (s : State) : s.hasBest = true ↔ s.tradeoff = false := by
  unfold hasBest candidates tradeoff
  cases s.canAct <;> simp
  cases (s.outcome true).le (s.outcome false) <;>
    cases (s.outcome false).le (s.outcome true) <;> simp

theorem frontier_nonempty (s : State) : s.frontier ≠ [] := by
  unfold frontier Loss.frontier candidates
  cases s.canAct <;> cases h : (s.outcome true).le (s.outcome false) <;>
    cases k : (s.outcome false).le (s.outcome true) <;>
      simp [Loss.dominates, h, k, List.eraseDups_cons]

/-- Potential strict Pareto savings against voluntary actions in this same state. -/
def improvements (s : State) (v : Votes) : List Loss :=
  s.frontier.filterMap fun alternative =>
    if alternative.dominates (s.loss v) then (s.loss v).saving alternative else none

/-- If one party is unwilling, no permitted vote can avoid the cancellation loss. -/
theorem unavoidable (s : State) (h : s.canAct = false) (v : Votes)
    (ok : s.allowed v = true) : s.loss v = s.outcome false := by
  have hm := (s.candidates_iff (s.loss v)).mpr ⟨v, ok, rfl⟩
  simpa [candidates, h] using hm

/-- A punitive veto is costly under explicit assumptions on *both* participants.
    This says nothing about an obligation to say yes. -/
theorem costly_veto (s : State) (v : Votes)
    (vetoed : v.a = false ∨ v.b = false) (possible : s.canAct = true)
    (a : s.now.a.cost true < s.now.a.cost false)
    (b : s.now.b.cost true < s.now.b.cost false) :
    s.allowed v = true ∧ (s.loss yes).dominates (s.loss v) = true := by
  obtain ⟨av, ok⟩ := Bool.and_eq_true_iff.mp possible
  simp [allowed, yes] at ok
  constructor
  · simp [allowed, ok]
  · rw [loss, loss, s.veto v vetoed]
    simp [joint, yes, av, outcome, Loss.dominates, Loss.le]
    omega

/-- Keep A's actual yes fixed. Remove only the decisive punitive motive of B.
    Consent to the alternative must be voluntary on both sides. -/
theorem remove_revenge (s : State) (av : s.available = true)
    (ok : s.allowed (s.answers .full) = true) (accepts : (s.answers .full).a = true)
    (p : pivotal s.now.b s.reactions.b = true)
    (a : s.now.a.cost true < s.now.a.cost false)
    (b : s.now.b.cost true < s.now.b.cost false) :
    s.allowed yes = true ∧ (s.loss yes).dominates (s.loss (s.answers .full)) = true := by
  have refuses : (s.answers .full).b = false := by
    simpa [answers] using (Bool.and_eq_true_iff.mp p).2
  have willing := ((pivotal_iff _ _).mp p).1
  have both : s.allowed yes = true := by
    simp [allowed, accepts] at ok
    simp [allowed, yes, willing, ok.1]
  exact ⟨both, (s.costly_veto _ (.inr refuses) (by simp [canAct, av, both]) a b).2⟩

/-- Change just the wasted expense, holding the decision and all other
    costs fixed. This intervention is only available before the trip. -/
def preventExpenseB (s : State) : State :=
  { s with now.b.expect.spent := 0 }

theorem early_warning (s : State) (v : Votes) (av : s.available = true)
    (cancelled : s.joint v = false) :
    (s.loss v).saving (s.preventExpenseB.loss v) = some ⟨0, s.now.b.expect.spent, 0⟩ := by
  have av' : s.preventExpenseB.available = true := av
  have cancelled' : s.preventExpenseB.joint v = false := cancelled
  rw [Loss.saving_exact]
  simp only [loss, cancelled, cancelled', outcome, av, av']
  simp [preventExpenseB, Person.cost, Expectation.harm, Loss.plus, Nat.add_assoc]

end State
end Relations
