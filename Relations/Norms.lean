import Relations.Model

namespace Relations.Norms

/-- One agent at one history. The other agent's choice and all past events
    are held fixed. A bundle records participation and settlement separately. -/
inductive Kind where | service | repair
  deriving DecidableEq
open Kind

structure Bundle where
  participates : Bool
  settled : Bool

def Bundle.withdraw (x : Bundle) : Bundle := { x with participates := false }

def Bundle.performs (x : Bundle) : Kind → Bool
  | service => x.participates
  | repair => x.settled

/-- Warrants, resulting duties and permissible outcomes are independent inputs. -/
structure Code where
  willing : Bool
  warrant : Kind → Prop
  duty : Kind → Prop
  permits : Bundle → Prop

namespace Code
variable (c : Code)

def Meets (x : Bundle) := ∀ k, c.duty k → x.performs k = true
def Free (x : Bundle) := x.participates = true → c.willing = true

def Enforcement := ∀ x, c.permits x → c.Meets x
def Completeness := ∀ x, c.Free x → c.Meets x → c.permits x
def Specificity := ∀ k, c.duty k → c.warrant k
def Inalienable := ¬ c.warrant service

def Withdrawal := ∀ x, c.permits x → c.permits x.withdraw

/-- A narrower criterion than the sufficient basis below. With a nonempty
    menu, duties enforced and no extra barriers, withdrawal is equivalent
    to having no duty to provide the service. -/
theorem withdrawal_iff (live : ∃ x, c.permits x) (enf : c.Enforcement)
    (complete : c.Completeness) : c.Withdrawal ↔ ¬ c.duty service := by
  constructor
  · rintro w d
    obtain ⟨x, hx⟩ := live
    have impossible := enf _ (w x hx) service d
    contradiction
  · intro noDuty x hx
    apply complete
    · intro h; contradiction
    · intro k hk
      cases k with
      | service => exact (noDuty hk).elim
      | repair => exact enf x hx repair hk

theorem withdrawal (enf : c.Enforcement) (complete : c.Completeness)
    (typed : c.Specificity) (revocable : c.Inalienable) : c.Withdrawal := by
  intro x hx
  exact ((c.withdrawal_iff ⟨x, hx⟩ enf complete).mpr
    (fun d => revocable (typed service d))) x hx

end Code

/-- The original willingness constraint with a possible separate obligation.
    The amount and origin of the repair may vary arbitrarily with history. -/
def personal (readyNow owes : Bool) : Code where
  willing := readyNow
  warrant k := k = repair ∧ owes = true
  duty k := k = repair ∧ owes = true
  permits x := (x.participates = true → readyNow = true) ∧
    (owes = true → x.settled = true)

theorem personal_basis (readyNow owes : Bool) :
    let c := personal readyNow owes
    c.Enforcement ∧ c.Completeness ∧ c.Specificity ∧ c.Inalienable := by
  refine ⟨?_, ?_, fun _ h => h, fun h => by cases h.1⟩
  · intro x hx k hk
    obtain ⟨rfl, h⟩ := hk
    exact hx.2 h
  · intro x free meets
    exact ⟨free, fun h => meets repair ⟨rfl, h⟩⟩

def unpaid : Bundle := ⟨true, false⟩

/-- Drop enforcement: participation gets an exception from paying a valid bill. -/
def exception : Code :=
  { personal true true with permits := fun x => x.participates = true ∨ x.settled = true }

theorem without_enforcement :
    exception.Completeness ∧ exception.Specificity ∧ exception.Inalienable ∧
    ¬ exception.Enforcement ∧ ¬ exception.Withdrawal := by
  refine ⟨fun _ _ m => .inr (m repair ⟨rfl,rfl⟩), fun _ h => h,
    (fun h => by cases h.1), ?_, ?_⟩
  · intro enf
    have := enf unpaid (.inl rfl) repair ⟨rfl,rfl⟩
    contradiction
  · intro w
    rcases w unpaid (.inl rfl) with h | h <;> contradiction

/-- Drop completeness: an extra gate bans abstention even without any duty. -/
def gate : Code := { personal true false with permits := fun x => x.participates = true }

theorem without_completeness :
    gate.Enforcement ∧ gate.Specificity ∧ gate.Inalienable ∧
    ¬ gate.Completeness ∧ ¬ gate.Withdrawal := by
  have enf : gate.Enforcement := fun _ _ _ h => by cases h.2
  have bad : ¬ gate.Withdrawal := fun w => by have := w unpaid rfl; contradiction
  exact ⟨enf, fun _ h => h, (fun h => by cases h.1),
    fun comp => bad (gate.withdrawal enf comp (fun _ h => h) (fun h => by cases h.1)), bad⟩

/-- A service obligation backed either by a repair warrant or a service warrant. -/
def binding (source : Kind) : Code where
  willing := true
  warrant k := k = source
  duty k := k = service
  permits x := x.participates = true

theorem binding_rules (k : Kind) :
    (binding k).Enforcement ∧ (binding k).Completeness ∧ ¬ (binding k).Withdrawal := by
  refine ⟨?_, fun _ _ m => m service rfl, fun w => by have := w unpaid rfl; contradiction⟩
  intro x hx kind duty
  change kind = service at duty
  subst kind
  exact hx

theorem without_specificity :
    let c := binding repair
    c.Enforcement ∧ c.Completeness ∧ c.Inalienable ∧ ¬ c.Specificity ∧ ¬ c.Withdrawal := by
  obtain ⟨e, c, w⟩ := binding_rules repair
  exact ⟨e, c, (fun h => by cases h), fun t => by have := t service rfl; contradiction, w⟩

theorem without_inalienability :
    let c := binding service
    c.Enforcement ∧ c.Completeness ∧ c.Specificity ∧ ¬ c.Inalienable ∧ ¬ c.Withdrawal := by
  obtain ⟨e, c, w⟩ := binding_rules service
  exact ⟨e, c, fun _ h => h, fun i => i rfl, w⟩

end Relations.Norms
