import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The Wiener increment in one subinterval is √(2 dt) times the real
coordinate under the probability density exp(-x²)/√π. Completing the
square gives its exponential moment, including the zero-width case. -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Real
open scoped ENNReal

def density (x : ℝ) := (√π)⁻¹ * Real.exp (-(x^2))
def white := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (density x))

theorem density_pos (x : ℝ) : 0 < density x := by unfold density; positivity

theorem white_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂white) = ∫ x, density x * f x := by
  have h : Measurable density := by unfold density; fun_prop
  have ha : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (density x) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [white, integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal ha]
  simp only [ENNReal.toReal_ofReal (density_pos _).le,smul_eq_mul]

theorem white_mgf (a : ℝ) :
    (∫ x, Real.exp (a*x) ∂white) = Real.exp (a^2 / 4) := by
  have ht (x : ℝ) : density x * Real.exp (a*x) =
      ((√π)⁻¹ * Real.exp (a^2/4)) * Real.exp (-1 * (x - a/2)^2) := by
    rw [density, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [white_integral]
  simp_rw [ht]
  rw [integral_const_mul]
  have hi := integral_sub_right_eq_self (μ:=volume) (fun x : ℝ => Real.exp (-1*x^2)) (a/2)
  rw [hi,integral_gaussian, div_one]
  have hp : 0 < √π := by positivity
  field_simp

theorem white_finite (a : ℝ) : Integrable (fun x => Real.exp (a*x)) white := by
  apply Integrable.of_integral_ne_zero
  rw [white_mgf]
  exact (Real.exp_pos _).ne'

instance : IsProbabilityMeasure white := by
  have h := white_mgf 0
  simp only [zero_mul, Real.exp_zero,zero_pow (by norm_num : 2 ≠ 0),zero_div,integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

def whiteStep (dt x : ℝ) := √(2*dt) * x

theorem gaussian_moment {dt : ℝ} (ht : 0 ≤ dt) (a b : ℝ) :
    Integrable (fun x => Real.exp (a * whiteStep dt x + b)) white ∧
    (∫ x, Real.exp (a * whiteStep dt x + b) ∂white) = Real.exp (dt*a^2/2 + b) := by
  simp_rw [whiteStep, ← mul_assoc, Real.exp_add]
  refine ⟨(white_finite _).mul_const _,?_⟩
  rw [integral_mul_const,white_mgf,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*dt)]
  congr 2
  ring

end Monitoring.Bond