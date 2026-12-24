import Monitoring.RawBound

/-! The physical average of a row follows from an unnormalized
component expansion under the reference measure. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}

variable {Z : Ω → Matrix (Occ (m+n)) E ℂ}

theorem row_meas (hz : entrywise Z) (i : Mode m) :
    Measurable (fun ω => radius (across m n (Z ω) i)) :=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ =>
    (corr_measurable hz (left m n i) (right m n j)).pow_const 2)

theorem row_int [IsFiniteMeasure (bornMeasure ξ Z)] (hz : entrywise Z)
    (i : Mode m) (hb : 0 ≤ b) :
    Integrable (fun ω => radius (across m n (Z ω) i)^b) (bornMeasure ξ Z) := by
  refine (integrable_const (1:ℝ)).mono' ((row_meas hz i).pow_const b).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)]
  exact Real.rpow_le_one (radius_nonneg _) (radius_le m n (Z ω) i) hb

def rowExpansion (ξ : Measure Ω) (Z : Ω → Matrix (Occ (m+n)) E ℂ) (i : Mode m)
    (u : Finset C) (D : C → Ω → Mat (m+n)) : Prop :=
  ∀ᵐ ω ∂ξ, ∀ j, moment (left m n i) (Z ω * (Z ω)ᴴ) (right m n j) =
    ∑ c ∈ u, moment (left m n i) (D c ω) (right m n j)

theorem mean_row (hz : entrywise Z) {i : Mode m} {u : Finset C}
    {D : C → Ω → Mat (m+n)} (h : rowExpansion ξ Z i u D)
    (fin : ∀ c ∈ u, Integrable (fun ω => schmidtSum (D c ω)) ξ) :
    Integrable (fun ω => radius (across m n (Z ω) i)) (bornMeasure ξ Z) ∧
    (∫ ω, radius (across m n (Z ω) i) ∂bornMeasure ξ Z) ≤
      ∑ c ∈ u, ∫ ω, schmidtSum (D c ω) ∂ξ := by
  have hs : Integrable (fun ω => ∑ c ∈ u, schmidtSum (D c ω)) ξ :=
    integrable_finset_sum u fin
  have hl : ∀ᵐ ω ∂ξ, probabilityWeight (Z ω) * radius (across m n (Z ω) i) ≤
      ∑ c ∈ u, schmidtSum (D c ω) := by
    filter_upwards [h] with ω hw
    exact sector_sum (left m n i) (right m n) (Z ω) u (fun c => D c ω) hw
  have ht := under_born hz (row_meas hz i) (fun _ => radius_nonneg _) hs hl
  rw [integral_finset_sum u fin] at ht
  exact ht

end Monitoring.Components
