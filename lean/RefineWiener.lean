import RefineMerge

/-! # Independent normalized increments and projection labels at fixed clocks -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

variable {J : Type} [Fintype J]

def intervalLength (t : ℕ → ℝ) (i : ℕ) := t (i+1) - t i

def WienerRecord (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (q n : ℕ) (t : ℕ → ℝ) (ω : Ω) : ((Fin n × J) → ℝ) × (Fin q → Bool) :=
  ((fun p => normalize (intervalLength t p.1.val)
    (W p.2 (t (p.1.val+1)) ω - W p.2 (t p.1.val) ω)), fun i => lamp i.val ω)

def incrementLaw (J : Type) [Fintype J] (q n : ℕ) :=
  (Measure.pi fun _ : Fin n × J => Bond.white).prod
    (Measure.pi fun _ : Fin q => (Measure.count : Measure Bool))

def WienerLaw (ξ : Measure Ω) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (q : ℕ) (T : ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℝ), 0 ≤ t 0 → t n ≤ T → (∀ i < n, t i < t (i+1)) →
    MeasurePreserving (WienerRecord W lamp q n t) ξ (incrementLaw J q n)

end Monitoring.Refine
