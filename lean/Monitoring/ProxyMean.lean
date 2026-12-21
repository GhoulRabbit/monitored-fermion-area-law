import Monitoring.Proxy

open Finset Matrix MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Finset ℕ} {L : ℕ} {b e H : ℝ}
  {x y : Ω → Rows A → J → ℝ}
  {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

def rowSqDiff (x y : Ω → Rows A → J → ℝ) (ω : Ω) (r : Rows A) :=
  ∑ j, (y ω r j - x ω r j)^2

theorem proxy_mean (hb : 0 < b) (hb' : b ≤ 1/2) (he : 0 < e) (size : A.card ≤ L)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (y ω) (Z ω) * full (X ω) (y ω) (Z ω) =
      full (X ω) (y ω) (Z ω))
    (intG : Integrable (fun ω => entropy b (herm ω).eigenvalues) P)
    (fin : Integrable (fun ω => ∑ r, radius (x ω r)^exponent b) P)
    (finD : Integrable (fun ω => ∑ r, rowSqDiff x y ω r) P)
    (finE : Integrable (fun ω => ∑ r, (rowSqDiff x y ω r)^b) P)
    (rows : (∫ ω, ∑ r, radius (x ω r)^exponent b ∂P) ≤ 2 * H)
    (dev : (∫ ω, ∑ r, rowSqDiff x y ω r ∂P) ≤ 8*L*e) :
    (∫ ω, entropy b (herm ω).eigenvalues ∂P) ≤
      coefficient b * H + prefactor b * L * e^b := by
  have cp : 0 ≤ coefficient b/2 := (half_pos (coefficient_pos hb)).le
  have z (ω : Ω) (r : Rows A) : 0 ≤ rowSqDiff x y ω r :=
    sum_nonneg fun _ _ => sq_nonneg _
  have df := expected_power_sum hb (by linarith) (show (0:ℝ) < 4*e by positivity)
    (row_count_le size) (rowSqDiff x y) (Filter.Eventually.of_forall z) finD finE
    (by linarith)
  calc
    _ ≤ ∫ ω, coefficient b/2 *
        ((∑ r, radius (x ω r)^exponent b) + (∑ r, (rowSqDiff x y ω r)^b)) ∂P := by
      apply integral_mono_ae intG ((fin.add finE).const_mul _)
      filter_upwards [pure] with ω hω
      apply (pure_entropy (herm ω) hω hb).trans
      apply mul_le_mul_of_nonneg_left _ cp
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_le_sum fun r _ => row_power_error hb hb' (x ω r) (y ω r)
    _ = coefficient b/2 * ((∫ ω, ∑ r, radius (x ω r)^exponent b ∂P)
          + (∫ ω, ∑ r, (rowSqDiff x y ω r)^b ∂P)) := by
      rw [integral_const_mul, integral_add fin finE]
    _ ≤ coefficient b/2 * (2*H+2*L*(4*e)^b) := mul_le_mul_of_nonneg_left (add_le_add rows df) cp
    _ = _ := by rw [mul_add, coeff_error hb' he]; ring
end Monitoring
