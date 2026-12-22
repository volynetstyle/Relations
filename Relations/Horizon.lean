import Relations.Pareto

namespace Relations

/-- A scenario supplies the consequences of a vote, including how people react.
    The same transition rule is used in every alternative history. -/
abbrev Transition := State → Votes → Frame × Pair Reaction

namespace State

def step (s : State) (world : Transition) (v : Votes) : State :=
  let (f, r) := world s v
  s.advance v f r

def voluntaryVotes (s : State) : List Votes :=
  [no, ⟨false, true⟩, ⟨true, false⟩, yes].filter s.allowed

theorem mem_voluntary (s : State) (v : Votes) :
    v ∈ s.voluntaryVotes ↔ s.allowed v = true := by
  obtain ⟨a, b⟩ := v
  cases a <;> cases b <;> simp [voluntaryVotes, yes, no]

/-- All achievable additional losses over n rounds. Keep different histories
    until the end: the same immediate cost may lead to different reactions. -/
def totals (s : State) (world : Transition) : Nat → List Loss
  | 0 => [⟨0, 0, 0⟩]
  | n + 1 => s.voluntaryVotes.flatMap fun v =>
      ((s.step world v).totals world n).map (s.loss v).plus

def reachable (s : State) (world : Transition) : Nat → Loss → Prop
  | 0, x => x = ⟨0, 0, 0⟩
  | n + 1, x => ∃ v, s.allowed v = true ∧ ∃ y,
      (s.step world v).reachable world n y ∧ (s.loss v).plus y = x

theorem totals_iff (s : State) (world : Transition) (n : Nat) (x : Loss) :
    x ∈ s.totals world n ↔ s.reachable world n x := by
  induction n generalizing s x with
  | zero => simp [totals, reachable]
  | succ n ih =>
    simp only [totals, reachable, List.mem_flatMap, mem_voluntary, List.mem_map, ih]

def horizon (s : State) (world : Transition) (n : Nat) : List Loss :=
  Loss.frontier (s.totals world n)

theorem horizon_iff (s : State) (world : Transition) (n : Nat) (x : Loss) :
    x ∈ s.horizon world n ↔ s.reachable world n x ∧
      ∀ y, s.reachable world n y → y.dominates x = false := by
  simp [horizon, Loss.frontier, totals_iff, List.any_eq_false]

end State
end Relations
