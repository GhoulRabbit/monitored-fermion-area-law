import Monitoring.Area
import Monitoring.Shell

open Finset MeasureTheory Matrix
noncomputable section
namespace Monitoring
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℕ}
  {T B α : ℝ} {d f : ℕ → ℝ} {x : Ω → Rows A → J → ℝ}
  {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

/-- This form also applies when the original record law is retained
    but its output covariance is replaced by a pure Gaussian proxy. -/
theorem graph_integral (ha : 0 < α) (hT : 0 ≤ T)
    (hd : ∀ i ∈ A, 0 ≤ d i ∧ d i ≤ 1)
    (pos : ∀ i ∈ A, 0 ≤ f i) (total : ∑ i ∈ A, f i ≤ B)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (x ω) (Z ω) * full (X ω) (x ω) (Z ω) =
      full (X ω) (x ω) (Z ω))
    (intS : Integrable (fun ω => entropy α (herm ω).eigenvalues) P)
    (intR : ∀ r, Integrable (fun ω => radius (x ω r)) P)
    (intF : ∀ r, Integrable (fun ω => radius (x ω r)^exponent α) P)
    (avg : ∀ r, (∫ ω, radius (x ω r) ∂P) ≤ d r.1.val * f r.1.val + T) :
    (∫ ω, entropy α (herm ω).eigenvalues ∂P) ≤
      coefficient α * graphBound A (exponent α) T B d := by
  let δ := exponent α
  let F := fun (r : Rows A) (ω : Ω) => radius (x ω r)^δ
  let G := fun i => (d i*f i+T)^δ
  have hp := coefficient_pos ha
  have e := exponent_mem ha
  have step (r : Rows A) : (∫ ω, F r ω ∂P) ≤ G r.1.val :=
    average_power e.1.le e.2 (Filter.Eventually.of_forall fun _ => radius_nonneg _)
      (intR r) (intF r) (avg r)
  have valid : ∀ r ∈ (univ : Finset (Rows A)), Integrable (F r) P := fun r _ => intF r
  calc
    _ ≤ ∫ ω, (coefficient α / 2) * ∑ r, F r ω ∂P := by
      apply integral_mono_ae intS ((integrable_finset_sum _ valid).const_mul _)
      filter_upwards [pure] with ω hω
      exact pure_entropy (herm ω) hω ha
    _ = (coefficient α / 2) * (∑ r, ∫ ω, F r ω ∂P) := by
      rw [integral_const_mul, integral_finset_sum _ valid]
    _ ≤ (coefficient α / 2) * ∑ r : Rows A, G r.1.val :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => step r) (by positivity)
    _ = coefficient α * (∑ i ∈ A, G i) := by rw [count_rows G]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_shell e.1 e.2 hT hd pos total) hp.le

end Monitoring
