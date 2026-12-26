import RefineAffine

/-! # Quadratic Gram remainders for one spectral value, at every time step. -/
noncomputable section
namespace Monitoring.Refine
open MeasureTheory Bond Filter Topology
open scoped ComplexConjugate

theorem exponential_residual (z : ℂ) (hz : z.re ≤ 0) :
    ‖(1-z)*Complex.exp z - 1‖ ≤ 4 * ‖z‖^2 := by
  by_cases h : ‖z‖ ≤ 1
  · rw [show (1-z)*Complex.exp z - 1 = Complex.exp z - 1 - z - z*(Complex.exp z - 1)
      by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    nlinarith only [Complex.norm_exp_sub_one_sub_id_le h,sq_nonneg ‖z‖,
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg z)]
  have he : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hz
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_one]
  have hp := (mul_le_of_le_one_right (norm_nonneg (1-z)) he).trans (norm_sub_le 1 z)
  rw [norm_one] at hp
  nlinarith only [hp,lt_of_not_ge h,sq_nonneg (‖z‖-1)]

theorem drift_nonpos (w : ℂ) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (itoDrift w a b * t).re ≤ 0 := by
  have he : (itoDrift w a b * t).re = -(Complex.normSq w) * b^2 / 2 * t := by
    simp only [itoDrift,← Complex.ofReal_pow,Complex.re_mul_ofReal,Complex.sub_re,
      Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re,Complex.I_re]
    ring
  rw [he]
  have hn := Complex.normSq_nonneg w
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (sq_nonneg _)) (by norm_num)) ht

theorem drift_quadratic (w : ℂ) (a : ℝ) {b t B : ℝ}
    (ht : 0 ≤ t) (hb : |b| ≤ B) :
    ‖itoDrift w a b * t‖ ^ 2 ≤ (rate w a B * B) ^ 2 * t ^ 2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he := drift_bound ht w a b
  rw [drift_log] at he
  refine (show ‖itoDrift w a b * t‖ ≤ rate w a |b| * |b| * t from
    by linarith only [he,norm_nonneg (itoDrift w a b * t)]).trans ?_
  have hp := (abs_nonneg _).trans hb
  unfold rate
  gcongr

theorem affine_near {t B b : ℝ} (ht : 0 ≤ t) (w : ℂ) (a : ℝ) (hb : |b| ≤ B) :
    ‖(∫ x, star (itoValue w a b t (whiteStep t x)) * response w a b t x ∂white) - 1‖ ≤
      4 * (rate w a B * B)^2 * t^2 ∧
    ‖(∫ x, star (itoValue w a b t (whiteStep t x)) * itoValue w a b t (whiteStep t x)
      ∂white) - 1‖ ≤ 4 * (rate w a B * B)^2 * t^2 := by
  rw [(ito_mixed ht w a b).2,(ito_square ht w a b).2,add_sub_cancel_left,
    norm_mul,norm_star,← pow_two,mul_assoc]
  have hd := drift_quadratic w a ht hb
  refine ⟨(exponential_residual _ (drift_nonpos w a b ht)).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num)),?_⟩
  linarith only [hd,sq_nonneg ‖itoDrift w a b * t‖]


end Monitoring.Refine
