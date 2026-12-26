import RefineMoment

/-! # Affine and exponential moments of the normalized Itô step. -/
noncomputable section
namespace Monitoring.Refine
open MeasureTheory Bond Filter Topology
open scoped ComplexConjugate

def delta (t x : ℝ) : ℂ := (whiteStep t x : ℂ)

theorem delta_integrable (t : ℝ) : Integrable (delta t) white := by
  have he (x : ℝ) : delta t x = ((Real.sqrt (2*t) : ℝ) : ℂ) * tilted 1 0 x := by
    simp only [delta,whiteStep,tilted,Complex.ofReal_mul,pow_one,zero_mul,Complex.exp_zero,mul_one]
  rw [funext he]
  exact (tilted_integrable 1 0).const_mul _

theorem delta_sq_integrable (t : ℝ) : Integrable (fun x => delta t x ^ 2) white := by
  have he (x : ℝ) : delta t x^2 = ((Real.sqrt (2*t) : ℝ) : ℂ)^2 * tilted 2 0 x := by
    simp only [delta,whiteStep,tilted,Complex.ofReal_mul,mul_pow,zero_mul,Complex.exp_zero,mul_one]
  simp_rw [he]
  exact (tilted_integrable 2 0).const_mul _

theorem delta_mean (t : ℝ) : (∫ x, delta t x ∂white) = 0 := by
  simp only [delta,whiteStep,Complex.ofReal_mul,integral_const_mul]
  have h : (∫ x : ℝ, (x:ℂ) ∂white) = 0 := by simpa [tilted] using tilted_one 0
  rw [h,mul_zero]

theorem delta_sq_mean {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, delta t x ^ 2 ∂white) = (t : ℂ) := by
  simp only [delta,whiteStep,Complex.ofReal_mul,mul_pow,integral_const_mul,
    ← Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
  have h : (∫ x : ℝ, (x:ℂ)^2 ∂white) = 1/2 := by simpa [tilted] using tilted_two
  simp only [Complex.ofReal_pow,h,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem delta_sample {t : ℝ} (ht : 0 ≤ t) (u v : ℂ) :
    Integrable (fun x => delta t x * sample t u v x) white ∧
    (∫ x, delta t x * sample t u v x ∂white) =
      (t:ℂ)*u*Complex.exp ((t:ℂ)*u^2/2+v) := by
  let r := ((Real.sqrt (2*t) : ℝ) : ℂ)
  have hr : r^2 = 2*(t:ℂ) := by
    simp only [r,← Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*t),
      Complex.ofReal_mul,Complex.ofReal_ofNat]
  have he (x : ℝ) : delta t x * sample t u v x =
      (r * Complex.exp v) * tilted 1 (u*r) x := by
    simp only [delta,sample,whiteStep,tilted,r,Complex.ofReal_mul,pow_one,
      Complex.exp_add,← mul_assoc]
    ring
  simp_rw [he]
  refine ⟨(tilted_integrable _ _).const_mul _,?_⟩
  rw [integral_const_mul,tilted_one,mul_pow,hr,
    show u^2 * (2*t) / 4 = t*u^2/2 by ring,Complex.exp_add]
  linear_combination u * Complex.exp (t*u^2/2) * Complex.exp v / 2 * hr


end Monitoring.Refine
