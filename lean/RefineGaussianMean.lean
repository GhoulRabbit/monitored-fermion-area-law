import BondMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # First moment of an exact Wiener pulse at arbitrary complex phase -/
noncomputable section
namespace Monitoring.Refine
open MeasureTheory Bond
open scoped ENNReal Real

theorem white_complex (g : ℝ → ℂ) :
    (∫ x, g x ∂white) = ∫ x, (density x : ℂ) * g x := by
  have h : Measurable density := by unfold density; fun_prop
  have ha : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (density x) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [white, integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal ha]
  simp only [ENNReal.toReal_ofReal (density_pos _).le,Complex.real_smul]

theorem white_cmgf (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z * x) ∂white) = Complex.exp (z ^ 2 / 4) := by
  let c := ((√Real.pi : ℝ) : ℂ)⁻¹ * ((Real.pi:ℂ) / -(-1:ℂ)) ^ (1 / 2 : ℂ)
  have aux (w : ℂ) : (∫ x : ℝ, Complex.exp (w * x) ∂white) = c * Complex.exp (w ^ 2 / 4) := by
    rw [white_complex]
    have he (x : ℝ) : (density x : ℂ) * Complex.exp (w * x) =
        ((√Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp ((-1:ℂ) * x ^ 2 + w * x + 0) := by
      simp [density,Complex.exp_add,Complex.ofReal_exp,mul_assoc]
    simp_rw [he]
    rw [integral_const_mul,integral_cexp_quadratic (b:=-1) (by simp)]
    unfold c
    rw [← mul_assoc,show (0:ℂ) - w^2 / (4 * -1) = w^2 / 4 by ring]
  have hc : c = 1 := by simpa using (aux 0).symm
  rw [aux,hc,one_mul]

theorem sample_mean {t : ℝ} (ht : 0 ≤ t) (u v : ℂ) :
    (∫ x, sample t u v x ∂white) = Complex.exp ((t:ℂ) * u ^ 2 / 2 + v) := by
  simp_rw [sample,whiteStep,Complex.ofReal_mul,← mul_assoc,Complex.exp_add]
  rw [integral_mul_const,white_cmgf,mul_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2*t),Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 2
  ring

theorem sample_integrable {t : ℝ} (ht : 0 ≤ t) (u v : ℂ) :
    Integrable (sample t u v) white := by
  apply Integrable.of_integral_ne_zero
  rw [sample_mean ht]
  exact Complex.exp_ne_zero _

theorem sample_drift {t : ℝ} (ht : 0 ≤ t) {u v : ℂ} (hc : logCost t u v = 0) :
    ‖(∫ x, sample t u v x ∂white) - 1‖ ≤ 2 * ‖(t:ℂ) * u ^ 2 / 2 + v‖ := by
  rw [sample_mean ht]
  let z := (t:ℂ) * u ^ 2 / 2 + v
  change ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖
  by_cases hz : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le hz
  have hr : z.re ≤ 0 := by
    simp only [z,Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pow_two]
    unfold logCost at hc
    nlinarith [mul_nonneg ht (sq_nonneg u.im),mul_nonneg ht (sq_nonneg u.re)]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,norm_one]
  linarith [Real.exp_le_one_iff.mpr hr]

end Monitoring.Refine
