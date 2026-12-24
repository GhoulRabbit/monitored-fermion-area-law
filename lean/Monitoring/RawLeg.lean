import Monitoring.RawTrace

/-! An exact one-leg expansion costs at most the sum of the component
trace norms. Its physical readout is measurable from K alone. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}

variable {K : Ω → Mat k}

theorem measurable_leg (hk : entrywise K) (a : Mode k) (Y : Auxiliary k) :
    Measurable (fun ω => schmidtSum (Sector.readout a (K ω) Y)) := by
  apply measurable_schmidt
  intro i j
  simp only [readout_slice]
  have h := (((constant_entries (chainMajorana a)).product hk).product
    (constant_entries (piece Y i j))).product hk.adjoint
  exact Finset.measurable_sum _ fun l _ => h l l

def legExpansion (ξ : Measure Ω) (K : Ω → Mat k) (a : Mode k) (Y : Auxiliary k)
    (u : Finset C) (D : C → Ω → Auxiliary k) : Prop :=
  ∀ᵐ ω ∂ξ, Sector.readout a (K ω) Y = ∑ c ∈ u, oneLeg a (D c ω)

theorem mean_leg (hk : entrywise K) {a : Mode k} {Y : Auxiliary k}
    {u : Finset C} {D : C → Ω → Auxiliary k} (h : legExpansion ξ K a Y u D)
    (fin : ∀ c ∈ u, Integrable (fun ω => schmidtSum (D c ω)) ξ) :
    Integrable (fun ω => schmidtSum (Sector.readout a (K ω) Y)) ξ ∧
    (∫ ω, schmidtSum (Sector.readout a (K ω) Y) ∂ξ) ≤
      ∑ c ∈ u, ∫ ω, schmidtSum (D c ω) ∂ξ := by
  have hs : Integrable (fun ω => ∑ c ∈ u, schmidtSum (D c ω)) ξ :=
    integrable_finset_sum u fin
  have hl : ∀ᵐ ω ∂ξ, schmidtSum (Sector.readout a (K ω) Y) ≤ ∑ c ∈ u, schmidtSum (D c ω) := by
    filter_upwards [h] with ω hw
    rw [hw]
    refine (schmidt_sum u (fun c => oneLeg a (D c ω))).trans ?_
    exact sum_le_sum fun _ _ => oneLeg_cost _ _
  have hi : Integrable (fun ω => schmidtSum (Sector.readout a (K ω) Y)) ξ := by
    refine hs.mono' (measurable_leg hk a Y).aestronglyMeasurable ?_
    filter_upwards [hl] with ω hw
    rwa [Real.norm_of_nonneg (schmidt_nonneg _)]
  exact ⟨hi,(integral_mono_ae hi hs hl).trans_eq (integral_finset_sum _ fin)⟩

end Monitoring.Components
