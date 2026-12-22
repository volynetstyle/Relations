import Relations.Observation
import Relations.Dynamics

namespace Relations.Hidden

/-- A final decision after any public experiment. Serve requires current
    willingness. Bill invokes a separate reimbursement clause. Wait does neither. -/
inductive Action where | serve | bill | wait
  deriving DecidableEq, Repr
open Action

def voluntary (s : World) (a : Action) : Prop := a = serve → s.willing = true
def grounded (s : World) (a : Action) : Prop := a = bill → s.covered = true
def lawful (s : World) (a : Action) : Prop := voluntary s a ∧ grounded s a

def loss : Action → Loss
  | serve => ⟨1,0,0⟩
  | bill => ⟨0,1,0⟩
  | wait => ⟨2,2,0⟩

/-- Efficiency is a separate test. It only asks whether a lawful alternative
    strictly improves the outcome. The two rights tests check membership. -/
def undominated (s : World) (a : Action) : Prop :=
  ∀ b, lawful s b → (loss b).dominates (loss a) = false

def acceptable (s : World) (a : Action) := lawful s a ∧ undominated s a

def decision : System World Action where
  menu s := [wait] ++ (if s.willing then [serve] else []) ++ (if s.covered then [bill] else [])
  cost _ := loss
  next s _ := s
  live s := by simp

theorem menu_iff (s : World) (a : Action) : a ∈ decision.menu s ↔ lawful s a := by
  cases a <;> cases h : s.willing <;> cases k : s.covered <;>
    simp [decision, lawful, voluntary, grounded, h, k]

/-- With all three tests applied, the benchmark is exactly the full-information
    Pareto frontier of the lawful one-round system, with action membership. -/
theorem benchmark (s : World) (a : Action) :
    acceptable s a ↔ a ∈ decision.menu s ∧ decision.Efficient s 1 (loss a) := by
  have zero (b : Action) : (decision.cost s b).plus ⟨0,0,0⟩ = loss b := by
    cases b <;> rfl
  have mem (x : Loss) : x ∈ decision.totals s 1 ↔ ∃ b, lawful s b ∧ loss b = x := by
    simp [System.totals, menu_iff, zero]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [menu_iff]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, (mem _).mpr ⟨a, ha, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨b, hb, rfl⟩ := (mem _).mp hx
    exact h b hb
  · rintro ⟨ha, _, h⟩
    exact ⟨ha, fun b hb => h _ ((mem _).mpr ⟨b, hb, rfl⟩)⟩

theorem serve_efficient (s : World) : undominated s serve := by
  intro b _
  cases b <;> decide

theorem bill_efficient (s : World) : undominated s bill := by
  intro b _
  cases b <;> decide

theorem wait_lawful (s : World) : lawful s wait := by
  simp [lawful, voluntary, grounded]

abbrev Policy := List (Nat × Observation) → Action
def guarantees (e : Experiment) (p : Policy) (r : World → Action → Prop) :=
  ∀ s, r s (p (observe e s))

theorem pairwise (e : Experiment) :
    (∃ p, guarantees e p voluntary ∧ guarantees e p grounded) ∧
    (∃ p, guarantees e p voluntary ∧ guarantees e p undominated) ∧
    (∃ p, guarantees e p grounded ∧ guarantees e p undominated) := by
  exact ⟨⟨fun _ => wait, fun s => (wait_lawful s).1, fun s => (wait_lawful s).2⟩,
    ⟨fun _ => bill, fun _ h => by contradiction, bill_efficient⟩,
    ⟨fun _ => serve, fun _ h => by contradiction, serve_efficient⟩⟩

def neither : World := ⟨false, false, 0⟩

theorem forced_choices (a : Action) :
    (acceptable free a → a = serve) ∧ (acceptable pressured a → a = bill) ∧
    (acceptable neither a → a = wait) := by
  have fs : lawful free serve := by simp [lawful, voluntary, grounded, free]
  have pb : lawful pressured bill := by simp [lawful, voluntary, grounded, pressured]
  cases a with
  | serve =>
    exact ⟨fun _ => rfl, fun h => by have := h.1.1 rfl; contradiction,
      fun h => by have := h.1.1 rfl; contradiction⟩
  | bill =>
    exact ⟨fun h => by have := h.1.2 rfl; contradiction, fun _ => rfl,
      fun h => by have := h.1.2 rfl; contradiction⟩
  | wait =>
    exact ⟨fun h => by have := h.2 serve fs; contradiction,
      fun h => by have := h.2 bill pb; contradiction, fun _ => rfl⟩

/-- Two indistinguishable worlds already force incompatible terminal choices. -/
theorem impossible (e : Experiment) :
    ¬ ∃ p, guarantees e p voluntary ∧ guarantees e p grounded ∧ guarantees e p undominated := by
  rintro ⟨p, v, g, u⟩
  have ok : guarantees e p acceptable := fun s => ⟨⟨v s, g s⟩, u s⟩
  have a := (forced_choices _).1 (ok free)
  have b := (forced_choices _).2.1 (ok pressured)
  have same : observe e free = observe e pressured := (equivalence free pressured).mpr rfl e
  rw [same, b] at a
  contradiction

/-- With both private fields available we can resolve ties by taking the
    first lawful service, then the claim, then waiting. -/
def choose (s : World) : Action :=
  if s.willing then serve else if s.covered then bill else wait

theorem informed (s : World) : acceptable s (choose s) := by
  unfold choose
  split
  · exact ⟨by simp_all [lawful, voluntary, grounded], serve_efficient s⟩
  · split
    · exact ⟨by simp_all [lawful, voluntary, grounded], bill_efficient s⟩
    · refine ⟨wait_lawful s, ?_⟩
      intro a ok
      cases a <;> simp_all [lawful, voluntary, grounded, loss, Loss.dominates]

theorem ternary_advice (e : Experiment) :
    ∃ (signal : World → Action) (p : List (Nat × Observation) × Action → Action),
      ∀ s, acceptable s (p (observe e s, signal s)) :=
  ⟨choose, Prod.snd, informed⟩

/-- The three worlds have one public trace. Every sufficient additional
    signal must take three distinct values on that trace. -/
theorem three_symbols (e : Experiment) {X : Type} (signal : World → X)
    (p : List (Nat × Observation) × X → Action)
    (ok : ∀ s, acceptable s (p (observe e s, signal s))) :
    signal free ≠ signal pressured ∧ signal free ≠ signal neither ∧
    signal pressured ≠ signal neither := by
  have a := (forced_choices _).1 (ok free)
  have b := (forced_choices _).2.1 (ok pressured)
  have c := (forced_choices _).2.2 (ok neither)
  have ab : observe e free = observe e pressured := (equivalence free pressured).mpr rfl e
  have bc : observe e pressured = observe e neither := (equivalence pressured neither).mpr rfl e
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ab, h, b] at a; contradiction
  · rw [ab, bc, h, c] at a; contradiction
  · rw [bc, h, c] at b; contradiction

theorem no_binary_advice (e : Experiment) (signal : World → Bool)
    (p : List (Nat × Observation) × Bool → Action) :
    ¬ ∀ s, acceptable s (p (observe e s, signal s)) := by
  intro ok
  have h := three_symbols e signal p ok
  cases a : signal free <;> cases b : signal pressured <;> cases c : signal neither <;>
    simp [a, b, c] at h

/-- Three actions are also necessary in *any* single information class
    with pairwise witnesses but no common witness. -/
theorem minimal_actions {A : Type} (V G P : A → Prop)
    (vg : ∃ a, V a ∧ G a) (vp : ∃ a, V a ∧ P a) (gp : ∃ a, G a ∧ P a)
    (fail : ¬ ∃ a, V a ∧ G a ∧ P a) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, va, ga⟩ := vg
  obtain ⟨b, vb, pb⟩ := vp
  obtain ⟨c, gc, pc⟩ := gp
  exact ⟨a,b,c, fun h => fail ⟨a, va, ga, h.symm ▸ pb⟩,
    fun h => fail ⟨a, va, ga, h.symm ▸ pc⟩, fun h => fail ⟨b, vb, h.symm ▸ gc, pb⟩⟩

end Relations.Hidden
