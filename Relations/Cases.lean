import Relations.Horizon

namespace Relations.Cases

def neutral : Pair Reaction := ⟨{}, {}⟩
def keen : Person := { wants := true, costNo := 3 }
def unwilling : Person := { costYes := 4 }
def bothKeen : Frame := { a := keen, b := keen }
def first : State := { now := { a := unwilling, b := keen } }

def later (r : Reaction) : State :=
  first.advance (first.answers .full) bothKeen ⟨{}, r⟩

def reunion := later {}
def changed := first.advance (first.answers .full)
  { bothKeen with b := { keen with costNo := 0 } } ⟨{}, { changed := true }⟩
def distrust := later { distrust := true }
def afraid := later { fear := true }
def punishment := later { revenge := true }
def mixed := later { fear := true, revenge := true }

-- 1. Symmetry cannot turn a permitted veto into a Pareto improvement.
theorem meeting :
    first.answers .full = ⟨false, true⟩ ∧ first.frontier = [⟨0, 3, 0⟩] ∧
    reunion.accumulated = ⟨0, 3, 0⟩ ∧ reunion.allowed ⟨true, false⟩ = true ∧
    reunion.answers .full = yes ∧ reunion.improvements ⟨true, false⟩ = [⟨3, 3, 0⟩] ∧
    reunion.hasBest = true := by decide

-- 2. The same outward 'no' now has no voluntary alternative that improves it.
theorem feelings :
    changed.answers .full = ⟨true, false⟩ ∧ changed.canAct = false ∧
    changed.loss (changed.answers .full) = ⟨3, 0, 0⟩ ∧
    changed.improvements (changed.answers .full) = [] := by decide

-- 3. Vary the signal, the cost already incurred and the reimbursement agreement.
def trip (signal : Signal) (spent : Nat) (covered := false) : State :=
  let x : Expectation := { signal, disappointment := 2, spent, covered }
  { now := { a := unwilling, b := { keen with expect := x } } }

def travel := trip .sincere 12
def misled := trip .misleading 12
def insured := trip .sincere 12 true
def warned := trip .none 0

theorem harm_fault_debt :
    travel.now.b.expect.induced = true ∧ travel.now.b.expect.harm false = 14 ∧
    travel.now.b.expect.fault = false ∧ travel.now.b.expect.reimbursement false = 0 ∧
    misled.now.b.expect.fault = true ∧ misled.now.b.expect.reimbursement false = 0 ∧
    insured.now.b.expect.fault = false ∧ insured.now.b.expect.reimbursement false = 12 ∧
    insured.allowed ⟨false, true⟩ = true := by decide

-- Once B has travelled, a different vote cannot recover the sunk cost.
-- Earlier notice is a separate counterfactual, assumed costless to send here.
theorem notice :
    misled.improvements (misled.answers .full) = [] ∧
    (misled.loss (misled.answers .full)).saving (warned.loss (warned.answers .full))
      = some ⟨0, 12, 0⟩ := by decide

-- 4. Disallowing self-coercion can move loss to B. No scalar ranking is assumed.
def giver : Person := { unwilling with gift := true }
def forced : Person := { unwilling with pressure := true }
def favor (p : Person) : State := { now := { a := p, b := keen } }
def sacrifice := favor forced
def freeGift := favor giver

theorem hidden_cost :
    sacrifice.answers .full = yes ∧ sacrifice.allowed yes = false ∧
    sacrifice.loss yes = ⟨4, 0, 0⟩ ∧ sacrifice.loss no = ⟨0, 3, 0⟩ ∧
    (sacrifice.loss yes).saving (sacrifice.loss no) = none ∧
    freeGift.allowed yes = true ∧ freeGift.hasBest = false ∧
    freeGift.frontier = [⟨0, 3, 0⟩, ⟨4, 0, 0⟩] := by decide

-- 5. Two rounds with reversed roles. Equal votes and losses do not identify consent.
def exchange (p : Person) : State :=
  let s := favor p
  s.advance (s.answers .full) { a := keen, b := p } neutral

def transcript (p : Person) : List Votes :=
  [(favor p).answers .full, (exchange p).answers .full]

def total (p : Person) : Loss :=
  let s := exchange p
  s.accumulated.plus (s.loss (s.answers .full))

def voluntary (p : Person) : Bool :=
  (favor p).allowed ((favor p).answers .full) &&
  (exchange p).allowed ((exchange p).answers .full)

theorem reciprocity :
    transcript giver = [yes, yes] ∧ transcript giver = transcript forced ∧
    total giver = ⟨4, 4, 0⟩ ∧ total giver = total forced ∧
    voluntary giver = true ∧ voluntary forced = false := by decide

theorem no_consent_classifier :
    ¬ ∃ classify : List Votes → Loss → Bool,
      ∀ p, classify (transcript p) (total p) = voluntary p := by
  rintro ⟨classify, h⟩
  have a := h giver
  have b := h forced
  rw [reciprocity.2.1, reciprocity.2.2.2.1, b] at a
  contradiction

-- 6. The blind/full experiment alone fails to identify the motive.
def probe (s : State) : Bool × Bool :=
  ((s.answers .blind).b, (s.answers .full).b)

def payback (s : State) : Bool := pivotal s.now.b s.reactions.b

theorem memory :
    probe punishment = (true, false) ∧ probe punishment = probe changed ∧
    probe punishment = probe distrust ∧ probe punishment = probe afraid ∧
    probe punishment = probe mixed ∧ payback punishment = true ∧
    payback changed = false ∧ payback distrust = false ∧ payback afraid = false ∧
    payback mixed = false ∧ punishment.improvements (punishment.answers .full)
      = [⟨3, 3, 0⟩] := by decide

theorem no_motive_classifier :
    ¬ ∃ classify : (Bool × Bool) → Bool, ∀ s, classify (probe s) = payback s := by
  rintro ⟨classify, h⟩
  have eq := h punishment
  rw [memory.2.1, h changed] at eq
  contradiction

-- Exhaust all 2^7 combinations of the Boolean inputs to reply. This is a
-- logical sweep, not an estimate of how frequently a motive occurs in life.
def memoryGrid : List (Person × Reaction) :=
  (List.range 128).map fun i =>
    ({ wants := i.testBit 0, gift := i.testBit 1, pressure := i.testBit 2 },
     { changed := i.testBit 3, distrust := i.testBit 4, fear := i.testBit 5,
       revenge := i.testBit 6 })

def switches := memoryGrid.filter fun (p, r) => reply p r .blind && !reply p r .full
def decisive := switches.filter fun (p, r) => pivotal p r

set_option maxRecDepth 4096 in
theorem sweep :
    memoryGrid.length = 128 ∧ switches.length = 45 ∧ decisive.length = 3 := by decide

-- 7. Willingness returns after the deadline, availability does not.
def once : State := { now := { first.now with expiryLoss := 8 } }
def tooLate := once.advance (once.answers .full) bothKeen neutral

theorem deadline :
    once.allowed (once.answers .full) = true ∧ once.frontier = [⟨0, 3, 8⟩] ∧
    tooLate.accumulated = ⟨0, 3, 8⟩ ∧ tooLate.answers .full = yes ∧
    tooLate.joint yes = false ∧ tooLate.loss yes = ⟨0, 0, 0⟩ := by decide

-- 8. Scaling the stakes cannot create an obligation to accept.
def highStakes (n : Nat) : State :=
  first.advance (first.answers .full)
    { a := { keen with costNo := n }, b := { unwilling with costYes := n } } neutral

theorem any_stakes (n : Nat) :
    (highStakes n).allowed ⟨true, false⟩ = true ∧
    (highStakes n).allowed yes = false ∧
    (highStakes n).loss ⟨true, false⟩ = ⟨n, 0, 0⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- Caregiving. Doing an optional shift now exhausts A before tomorrow's
-- more important shift. Resting preserves capacity and costs each person 3.
def care : State := { now := bothKeen }
def shifts : Transition := fun s v =>
  let urgent : Person := { keen with costNo := 10 }
  let a := if s.joint v then { urgent with wants := false } else urgent
  (⟨a, urgent, true, 0⟩, neutral)

theorem planning :
    care.frontier = [⟨0, 0, 0⟩] ∧
    (care.step shifts yes).frontier = [⟨10, 10, 0⟩] ∧
    care.horizon shifts 2 = [⟨3, 3, 0⟩] ∧
    (care.loss yes).plus ⟨10, 10, 0⟩ = ⟨10, 10, 0⟩ ∧
    (Loss.mk 10 10 0).saving ⟨3, 3, 0⟩ = some ⟨7, 7, 0⟩ := by decide

-- A threatened penalty makes refusal costly. Reducing recorded pain
-- does not authorize a forced yes.
def overtime : State :=
  { now := { a := { forced with costNo := 15 }, b := keen } }

theorem threat :
    overtime.answers .full = yes ∧ overtime.allowed yes = false ∧
    (overtime.loss yes).dominates (overtime.loss no) = true ∧
    overtime.frontier = [⟨15, 3, 0⟩] := by decide

-- Money. A voluntary loan can impose risk on A. An independent reimbursement
-- clause can survive a refusal, but cannot compel a new loan.
def loan : State :=
  { now := { a := { giver with costYes := 20 },
             b := { keen with expect := { covered := true, spent := 6 } } } }

theorem lending :
    loan.now.b.expect.reimbursement false = 6 ∧ loan.allowed ⟨false, true⟩ = true ∧
    loan.frontier = [⟨0, 9, 0⟩, ⟨20, 0, 0⟩] := by decide

-- Intimacy: a prior yes never supplies the missing present yes.
def withdrawn := care.advance yes first.now neutral

theorem renewed_consent :
    withdrawn.answers .full = ⟨false, true⟩ ∧ withdrawn.joint (withdrawn.answers .full) = false ∧
    withdrawn.allowed yes = false := by decide

end Relations.Cases
