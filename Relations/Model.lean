import Std

namespace Relations

structure Pair (α : Type) where
  a : α
  b : α
  deriving Repr, DecidableEq, Inhabited

abbrev Votes := Pair Bool

def yes : Votes := ⟨true, true⟩
def no : Votes := ⟨false, false⟩

/-- Information given by the other party. A sincere assurance may still fail. -/
inductive Signal where
  | none | sincere | misleading
  deriving Repr, DecidableEq, Inhabited

/-- The holder's disappointment and sunk costs if the proposal falls through.
    'covered' models a separate agreement to reimburse those costs. -/
structure Expectation where
  signal : Signal := .none
  disappointment : Nat := 0
  spent : Nat := 0
  covered : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Expectation.harm (x : Expectation) (done : Bool) : Nat :=
  if done then 0 else x.disappointment + x.spent

def Expectation.induced (x : Expectation) : Bool := x.signal != .none

/-- Narrow convention: fault for misleading information, independent of consent. -/
def Expectation.fault (x : Expectation) : Bool := x.signal == .misleading

def Expectation.reimbursement (x : Expectation) (done : Bool) : Nat :=
  if x.covered && !done then x.spent else 0

structure Person where
  wants : Bool := false
  gift : Bool := false       -- freely willing for the other's sake
  pressure : Bool := false   -- would say yes even without free willingness
  costYes : Nat := 0
  costNo : Nat := 0
  expect : Expectation := {}
  deriving Repr, DecidableEq, Inhabited

def Person.cost (p : Person) (done : Bool) : Nat :=
  if done then p.costYes else p.costNo + p.expect.harm false

structure Frame where
  a : Person
  b : Person
  available : Bool := true
  expiryLoss : Nat := 0     -- positive iff missing this round closes the opportunity
  deriving Repr, DecidableEq, Inhabited

/-- Independent flags allow mixed motives. These are inputs, not diagnoses. -/
structure Reaction where
  changed : Bool := false
  distrust : Bool := false
  fear : Bool := false
  revenge : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Reaction.blocks (r : Reaction) : Bool := r.changed || r.distrust || r.fear

inductive Mode where
  | blind     -- temporarily ignore remembered effects
  | causal    -- restore all except the wish to punish
  | full
  deriving DecidableEq, Repr

def ready (p : Person) (r : Reaction) : Bool :=
  (p.wants || p.gift) && !r.blocks

def reply (p : Person) (r : Reaction) (m : Mode) : Bool :=
  let willing := match m with
    | .blind => p.wants || p.gift
    | .causal => ready p r
    | .full => ready p r && !r.revenge
  willing || p.pressure

/-- A switch caused by removing only retaliation, with all other inputs fixed. -/
def pivotal (p : Person) (r : Reaction) : Bool :=
  reply p r .causal && !reply p r .full

theorem pivotal_iff (p : Person) (r : Reaction) :
    pivotal p r = true ↔ ready p r = true ∧ r.revenge = true ∧ p.pressure = false := by
  unfold pivotal reply
  cases ready p r <;> cases r.revenge <;> cases p.pressure <;> simp

structure Loss where
  a : Nat
  b : Nat
  future : Nat
  deriving Repr, DecidableEq, Inhabited

def Loss.plus (x y : Loss) : Loss := ⟨x.a + y.a, x.b + y.b, x.future + y.future⟩

/-- A record of what actually happened, including an externally supplied update
    of the active reactions. The newest record is at the head of the history. -/
structure Event where
  frame : Frame
  votes : Votes
  done : Bool
  loss : Loss
  reactions : Pair Reaction
  deriving Repr, DecidableEq, Inhabited

structure State where
  now : Frame
  history : List Event := []
  deriving Repr, DecidableEq, Inhabited

namespace State

def reactions (s : State) : Pair Reaction :=
  match s.history with
  | [] => ⟨{}, {}⟩
  | e :: _ => e.reactions

def accumulated (s : State) : Loss :=
  s.history.foldr (fun e total => e.loss.plus total) ⟨0, 0, 0⟩

/-- One trajectory tracks one opportunity. A different opportunity starts a new one. -/
def available (s : State) : Bool :=
  s.now.available && s.accumulated.future == 0

def answers (s : State) (m : Mode := .full) : Votes :=
  ⟨reply s.now.a s.reactions.a m, reply s.now.b s.reactions.b m⟩

def joint (s : State) (v : Votes) : Bool := s.available && v.a && v.b

/-- Admissible votes for a counterfactual. Refusal is always available.
    A freely chosen gift is possible, a forced yes is excluded. -/
def allowed (s : State) (v : Votes) : Bool :=
  (!v.a || ready s.now.a s.reactions.a) && (!v.b || ready s.now.b s.reactions.b)

def outcome (s : State) (done : Bool) : Loss :=
  if s.available then
    ⟨s.now.a.cost done, s.now.b.cost done, if done then 0 else s.now.expiryLoss⟩
  else ⟨0, 0, 0⟩

def loss (s : State) (v : Votes) : Loss := s.outcome (s.joint v)

def advance (s : State) (v : Votes) (next : Frame) (after : Pair Reaction) : State :=
  ⟨next, ⟨s.now, v, s.joint v, s.loss v, after⟩ :: s.history⟩

theorem veto (s : State) (v : Votes) (h : v.a = false ∨ v.b = false) :
    s.joint v = false := by
  rcases h with ha | hb <;> simp_all [joint]

theorem no_consent_debt (s : State) :
    (∀ b, s.allowed ⟨false, b⟩ = (!b || ready s.now.b s.reactions.b)) ∧
    (∀ a, s.allowed ⟨a, false⟩ = (!a || ready s.now.a s.reactions.a)) := by
  simp [allowed]

theorem withdraw (s : State) (v : Votes) (ok : s.allowed v = true) :
    s.allowed ⟨false, v.b⟩ = true ∧ s.allowed ⟨v.a, false⟩ = true := by
  simp only [allowed, Bool.and_eq_true] at ok
  exact ⟨ok.2, by simpa [allowed] using ok.1⟩

theorem can_decline (s : State) : s.allowed no = true := by simp [allowed, no]

theorem accumulate_step (s : State) (v : Votes) (f : Frame) (r : Pair Reaction) :
    (s.advance v f r).accumulated = (s.loss v).plus s.accumulated := by
  rfl

theorem remains_closed (s : State) (v : Votes) (f : Frame) (r : Pair Reaction)
    (h : s.accumulated.future > 0) :
    (s.advance v f r).accumulated.future > 0 := by
  rw [accumulate_step]
  unfold Loss.plus
  simp only
  omega

theorem missed_deadline (s : State) (v : Votes) (f : Frame) (r : Pair Reaction)
    (openNow : s.available = true) (miss : s.joint v = false)
    (once : s.now.expiryLoss > 0) : (s.advance v f r).available = false := by
  unfold available
  rw [accumulate_step]
  simp [loss, outcome, miss, openNow, Loss.plus, Nat.ne_of_gt once]

end State
end Relations
