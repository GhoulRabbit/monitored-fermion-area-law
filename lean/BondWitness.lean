import BondCircle
import TwinDecay

/-! A polar test chosen after fixing the outcome. No measurability of
the chosen polar decomposition as a function of the record is needed. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Metric
open scoped ComplexConjugate
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem test_norm (X : Operator D) {V : Operator D} (hv : leftContraction V) :
    ‖(X * Vᴴ).trace‖ ≤ schmidtSum X := by
  let z := (X * Vᴴ).trace
  have h := schmidt_dual (conj z • X) hv
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,schmidt_complex] at h
  change (conj z * z).re ≤ ‖conj z‖ * schmidtSum X at h
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    pow_two,Complex.norm_conj] at h
  rcases eq_or_ne z 0 with e|e
  · change ‖z‖ ≤ _
    rw [e,norm_zero]
    exact schmidt_nonneg X
  · exact le_of_mul_le_mul_left h (norm_pos_iff.mpr e)

variable {R : ℝ} {F : ℂ → Operator D}

omit [DecidableEq D] in
theorem analytic_test
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (closedBall 0 R))
    (V : Operator D) :
    DifferentiableOn ℂ (fun z => (F z * Vᴴ).trace) (closedBall 0 R) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  apply DifferentiableOn.sum
  intro i _
  apply DifferentiableOn.sum
  intro j _
  exact (hf i j).mul_const _

theorem increment (hr : 1 < R)
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (closedBall 0 R))
    (hi : Integrable (fun θ => schmidtSum (F (circleMap 0 R θ))) angleLaw) :
    (2 * Real.pi) * schmidtSum (F 1 - F 0) ≤
      (R-1)⁻¹ * ∫ θ, schmidtSum (F (circleMap 0 R θ)) ∂angleLaw := by
  obtain ⟨V,hv,_,he⟩ := polar_witness (F 1 - F 0)
  have hs := secant hr (analytic_test hf V)
  rw [← trace_sub,← Matrix.sub_mul,he,schmidt_trace] at hs
  have e := congrArg norm hs
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.two_pi_pos.le,
    Real.norm_of_nonneg (schmidt_nonneg _)] at e
  rw [← e,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with θ
  rw [norm_mul,norm_inv]
  refine mul_le_mul ?_ (test_norm _ hv) (norm_nonneg _) (inv_nonneg.mpr (by linarith))
  rw [← one_div,← one_div (R-1)]
  apply one_div_le_one_div_of_le (by linarith : 0 < R-1)
  have g := norm_sub_norm_le (circleMap 0 R θ) (1:ℂ)
  rwa [norm_circleMap_zero,abs_of_pos (by linarith : 0 < R),norm_one] at g

end Monitoring.Bond
