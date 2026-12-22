import Relations.Model

namespace Relations

/-- A policy can choose an acceptable action iff the acceptable sets intersect
    on every information class. Any default works for unreachable observations. -/
theorem policy_iff {S O A : Type} (obs : S → O) (ok : S → A → Prop) :
    (∃ p : O → A, ∀ s, ok s (p (obs s))) ↔
    ∀ o, ∃ a, ∀ s, obs s = o → ok s a := by
  constructor
  · rintro ⟨p, hp⟩ o
    exact ⟨p o, fun s e => e ▸ hp s⟩
  · intro h
    exact ⟨fun o => Classical.choose (h o), fun s => Classical.choose_spec (h (obs s)) s rfl⟩

/-- Exactly which extra signals let an observer recover a hidden Boolean? -/
theorem signal_iff {S O X : Type} (obs : S → O) (signal : S → X) (latent : S → Bool) :
    (∃ f : O × X → Bool, ∀ s, f (obs s, signal s) = latent s) ↔
    ∀ s t, obs s = obs t → signal s = signal t → latent s = latent t := by
  constructor
  · rintro ⟨f, h⟩ s t ho hx
    rw [← h s, ← h t, ho, hx]
  · intro h
    apply (policy_iff (fun s => (obs s, signal s)) (fun s b => b = latent s)).mpr
    intro o
    by_cases e : ∃ s, (obs s, signal s) = o
    · obtain ⟨s, rfl⟩ := e
      exact ⟨latent s, fun t ht => h s t (congrArg Prod.fst ht.symm) (congrArg Prod.snd ht.symm)⟩
    · exact ⟨false, fun s hs => (e ⟨s, hs⟩).elim⟩

/-- Well-founded adaptive experiments. The next query may depend on the answer. -/
inductive Test (I O : Type) where
  | stop
  | ask (input : I) (continueWith : O → Test I O)

structure Machine (S I O : Type) where
  read : S → I → O
  step : S → I → S

namespace Machine
variable {S I O : Type} (m : Machine S I O)

def trace (s : S) : Test I O → List (I × O)
  | .stop => []
  | .ask i k =>
    let o := m.read s i
    (i, o) :: trace (m.step s i) (k o)

def equivalent (s t : S) : Prop := ∀ e, m.trace s e = m.trace t e

def observational : Setoid S where
  r := m.equivalent
  iseqv := ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩

theorem bisimulation {R : S → S → Prop}
    (stable : ∀ s t, R s t → ∀ i, m.read s i = m.read t i ∧ R (m.step s i) (m.step t i))
    {s t : S} (h : R s t) : m.equivalent s t := by
  intro e
  induction e generalizing s t with
  | stop => rfl
  | ask i k ih =>
    obtain ⟨same, next⟩ := stable _ _ h i
    simp only [trace, same, ih _ next]

/-- The property can be evaluated on the observational quotient exactly if
    it is constant across experimentally indistinguishable states. -/
theorem descends_iff (latent : S → Bool) :
    (∃ f : Quotient m.observational → Bool, ∀ s, f (Quotient.mk _ s) = latent s) ↔
    ∀ s t, m.equivalent s t → latent s = latent t := by
  constructor
  · rintro ⟨f, h⟩ s t e
    exact (h s).symm.trans ((congrArg f (Quotient.sound e)).trans (h t))
  · intro h
    exact ⟨Quotient.lift latent h, fun _ => rfl⟩

end Machine

namespace Hidden

/-- The public state records prior workload. The other two fields are private.
    A covered claim has an independently documented basis in this world. -/
structure World where
  willing : Bool
  covered : Bool
  workload : Nat

def free : World := ⟨true, false, 0⟩
def pressured : World := ⟨false, true, 0⟩

/-- Probes vary task size. Pressure makes the outward answer identical for
    every size. Neither the consent check nor the contract is a public query. -/
def worker (s : World) (size : Nat) : Person :=
  { wants := s.willing, pressure := !s.willing, costYes := size + s.workload }

abbrev Observation := Bool × Loss
abbrev Experiment := Test Nat Observation

def publicView : Machine World Nat Observation where
  read s i := (reply (worker s i) {} .full, ⟨(worker s i).cost true, 0, 0⟩)
  step s i := { s with workload := s.workload + i }

theorem equivalence (s t : World) :
    publicView.equivalent s t ↔ s.workload = t.workload := by
  constructor
  · intro h
    have same := h (.ask 0 fun _ => .stop)
    simpa [Machine.trace, publicView, worker, Person.cost] using
      congrArg (fun xs => xs.map (fun p => p.2.2.a)) same
  · apply publicView.bisimulation (R := fun u v => u.workload = v.workload)
    intro u v eq i
    simp [publicView, worker, reply, ready, Reaction.blocks, Person.cost, eq]

def observe (e : Experiment) (s : World) := publicView.trace s e

theorem no_finite_test (e : Experiment) :
    ¬ ∃ f : List (Nat × Observation) → Bool, ∀ s, f (observe e s) = s.willing := by
  rintro ⟨f, h⟩
  have eq : observe e free = observe e pressured := (equivalence free pressured).mpr rfl e
  have hf := h free
  rw [eq, h pressured] at hf
  contradiction

theorem no_quotient_classifier :
    ¬ ∃ f : Quotient publicView.observational → Bool,
      ∀ s, f (Quotient.mk _ s) = s.willing := by
  intro h
  have clash := (publicView.descends_iff World.willing).mp h free pressured
    ((equivalence free pressured).mpr rfl)
  contradiction

/-- A two-valued measurement suffices. In this family pressure is exactly
    complementary to willingness, a substantive assumption about the sensor. -/
theorem one_bit (e : Experiment) :
    ∃ f : List (Nat × Observation) × Bool → Bool,
      ∀ s, f (observe e s, (worker s 0).pressure) = s.willing :=
  ⟨fun p => !p.2, fun s => by simp [worker]⟩

theorem signal_lower_bound (e : Experiment) {X : Type} (signal : World → X)
    (h : ∃ f : List (Nat × Observation) × X → Bool,
      ∀ s, f (observe e s, signal s) = s.willing) :
    signal free ≠ signal pressured := by
  intro same
  have clash := (signal_iff (observe e) signal World.willing).mp h free pressured
    ((equivalence free pressured).mpr rfl e) same
  contradiction

end Hidden
end Relations
