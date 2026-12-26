import RefineEuler
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Gaussian moments from differentiation under the integral sign. -/
noncomputable section
namespace Monitoring.Refine
open MeasureTheory Bond Filter Topology
open scoped ComplexConjugate

def tilted (n : ℕ) (z : ℂ) (x : ℝ) : ℂ := (x:ℂ)^n * Complex.exp (z*x)

theorem tilted_meas (n : ℕ) (z : ℂ) : Measurable (tilted n z) := by
  unfold tilted; fun_prop

theorem tilted_bound (n : ℕ) {z : ℂ} {c : ℝ} (h : ‖z‖ ≤ c) (x : ℝ) :
    ‖tilted n z x‖ ≤ Real.exp ((n+c)*x) + Real.exp (-(n+c)*x) := by
  rw [tilted,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  have hn : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have hr := Complex.re_le_norm (z * x)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hr
  have hs := hr.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hn n)
    (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,← add_mul]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hx,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem tilted_integrable (n : ℕ) (z : ℂ) : Integrable (tilted n z) white :=
  ((white_finite ((n:ℝ)+‖z‖)).add (white_finite (-((n:ℝ)+‖z‖)))).mono'
    (tilted_meas n z).aestronglyMeasurable (Eventually.of_forall (tilted_bound n le_rfl))

theorem tilted_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (fun p => ∫ x, tilted n p x ∂white)
      (∫ x, tilted (n+1) z x ∂white) z := by
  let c := (↑(n+1:ℕ):ℝ) + (1+‖z‖)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=tilted n) (F':=tilted (n+1)) (x₀:=z) (μ:=white) (ε:=1)
    (bound:=fun x => Real.exp (c*x)+Real.exp (-c*x))
    zero_lt_one (Eventually.of_forall fun p => (tilted_meas n p).aestronglyMeasurable)
    (tilted_integrable n z) (tilted_meas (n+1) z).aestronglyMeasurable
    _ ((white_finite c).add (white_finite (-c))) _).2
  · refine Eventually.of_forall fun x p hp => tilted_bound _ ?_ x
    have he := Metric.mem_ball.mp hp
    rw [dist_eq_norm] at he
    have hx := norm_add_le (p-z) z
    rw [sub_add_cancel] at hx
    exact hx.trans (add_le_add he.le le_rfl)
  · refine Eventually.of_forall fun x p _ => ?_
    convert ((((hasDerivAt_id' p).mul_const (x:ℂ)).cexp).const_mul ((x:ℂ)^n)) using 1
    simp only [tilted,pow_succ]
    ring

theorem tilted_one (z : ℂ) :
    (∫ x, tilted 1 z x ∂white) = Complex.exp (z^2/4) * (z/2) := by
  have hd := tilted_deriv 0 z
  have he : (fun p => ∫ x, tilted 0 p x ∂white) = (fun p => Complex.exp (p^2 / 4)) := by
    funext p
    simp only [tilted,pow_zero,one_mul,white_cmgf]
  rw [he] at hd
  exact hd.unique (by
    convert ((hasDerivAt_pow 2 z).div_const (4:ℂ)).cexp using 1
    norm_num; ring)

theorem tilted_two :
    (∫ x, tilted 2 0 x ∂white) = 1/2 := by
  have hd := tilted_deriv 1 0
  have he : (fun p => ∫ x, tilted 1 p x ∂white) = (fun p => Complex.exp (p^2/4)*(p/2)) :=
    funext tilted_one
  rw [he] at hd
  exact hd.unique (by
    convert (((hasDerivAt_pow 2 (0:ℂ)).div_const (4:ℂ)).cexp.mul
      ((hasDerivAt_id' (0:ℂ)).div_const (2:ℂ))) using 1
    norm_num)

end Monitoring.Refine
