import Relations.Policy
import Relations.Gate

namespace Relations.Probe
open Hidden

/-- One preparation step, then one binding action. Neither preparation
    changes the world. Only the paid check reveals which world is current. -/
inductive Query where | skip | check
  deriving DecidableEq, Repr

def world (b : Bool) := if b then free else pressured

def observe (q : Query) (b : Bool) : Bool := q == .check && b

def price : Query → Loss
  | .skip => ⟨0,0,0⟩
  | .check => ⟨1,1,0⟩

structure Policy where
  query : Query
  finish : Bool → Action

def Policy.action (p : Policy) (b : Bool) := p.finish (observe p.query b)

def Wins (p : Policy) := ∀ b, acceptable (world b) (p.action b)
def total (p : Policy) (b : Bool) := (price p.query).plus (loss (p.action b))

def Feasible (B : Bool → Prop) := ∃ a, ∀ b, B b → acceptable (world b) a

def CreatesFeasibility (q : Query) :=
  ¬ Feasible (fun _ => True) ∧ ∀ o, Feasible (fun b => observe q b = o)

def validate : Policy := ⟨.check, fun b => choose (world b)⟩

theorem no_direct : ¬ Feasible (fun _ => True) := by
  rintro ⟨a, h⟩
  have left := (forced_choices a).1 (h true trivial)
  have right := (forced_choices a).2.1 (h false trivial)
  rw [left] at right
  contradiction

theorem informative : CreatesFeasibility .check := by
  refine ⟨no_direct, fun o => ⟨choose (world o), ?_⟩⟩
  intro b h
  have eq : b = o := by simpa [observe] using h
  subst o
  exact informed _

theorem wins : Wins validate := by
  intro b
  cases b <;> exact informed _

theorem necessary (p : Policy) (h : Wins p) : p.query = .check := by
  cases p with
  | mk q finish =>
    cases q with
    | check => rfl
    | skip => exact (no_direct ⟨finish false, fun b _ => h b⟩).elim

/-- No cheaper policy wins. In this example all robust policies even have
    identical TOTAL losses in each possible world. -/
theorem optimal (p : Policy) (h : Wins p) :
    (price p.query).dominates (price .check) = false ∧
    ∀ b, total p b = total validate b := by
  constructor
  · rw [necessary p h]; decide
  · intro b
    have same : p.action b = validate.action b := by
      cases b
      · exact (forced_choices _).2.1 (h false)
      · exact (forced_choices _).1 (h true)
    simp only [total, necessary p h, same]
    rfl

theorem necessary_costly_probe :
    (price .skip).dominates (price .check) = true ∧
    (price .check).a > 0 ∧ (price .check).b > 0 ∧
    CreatesFeasibility .check ∧ Wins validate ∧
    ∀ p, Wins p → p.query = .check ∧
      (price p.query).dominates (price .check) = false ∧
      ∀ b, (total p b).dominates (total validate b) = false := by
  refine ⟨rfl, by decide, by decide, informative, wins, fun p h =>
    ⟨necessary p h, (optimal p h).1, fun b => ?_⟩⟩
  rw [(optimal p h).2 b]
  simp [Loss.dominates]

/-- A clairvoyant agent could skip and take the same terminal action.
    This is why the strategy-level comparison above uses the same information. -/
theorem clairvoyant (b : Bool) :
    ∃ p, p.query = .skip ∧ acceptable (world b) (p.action b) ∧
      (total p b).dominates (total validate b) = true := by
  exact ⟨⟨.skip, fun _ => choose (world b)⟩, rfl, informed _, by cases b <;> decide⟩

/-- Executable instance of the two-step witness. -/
def instanceGate : Gate Bool Action Query where
  actions := [.serve, .bill, .wait]
  probes := [.skip, .check]
  ok b a := a == choose (world b)
  permitted _ _ := true
  step b _ := b
  read b q := observe q b
  price := price

theorem terminal_iff (b : Bool) (a : Action) :
    instanceGate.ok b a = true ↔ acceptable (world b) a := by
  change (a == choose (world b)) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · rintro rfl; exact informed _
  · cases b
    · exact (forced_choices _).2.1
    · exact (forced_choices _).1

theorem creates_intersection : instanceGate.Informative [false,true] .check := by
  refine ⟨by intro h; exact h rfl, by decide, fun _ _ => rfl, ?_⟩
  intro o _
  cases o <;> unfold Gate.Feasible <;> decide

theorem synthesized :
    instanceGate.frontier [false,true] 0 = [] ∧
    instanceGate.frontier [false,true] 1 =
      [.probe .check (.commit .bill) (.commit .serve)] ∧
    instanceGate.budgets [false,true] 1 = [⟨1,1,0⟩] := by decide

/-- A preparatory step with a constant observation can enable a later test.
    The state is (hidden branch, access granted). Nothing is revealed by skip. -/
def staged : Gate (Bool × Bool) Action Query where
  actions := instanceGate.actions
  probes := instanceGate.probes
  ok s := instanceGate.ok s.1
  permitted s q := q == .skip || s.2
  step s _ := (s.1, true)
  read s q := observe q s.1
  price _ := ⟨1,1,0⟩

theorem staged_access :
    let initial := [(false,false), (true,false)]
    staged.frontier initial 1 = [] ∧
    staged.frontier initial 2 =
      [.probe .skip (.probe .check (.commit .bill) (.commit .serve)) .blocked] ∧
    staged.budgets initial 2 = [⟨2,2,0⟩] := by decide

end Relations.Probe
