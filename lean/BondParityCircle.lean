import BondCircle

/-! Splitting an analytic bond according to its even and odd powers.
The two exact Cauchy kernels have pointwise budgets 1/(R²−1) and
R/(R²−1). These add to the unsplit mixed-difference budget. -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Metric Complex
variable {R : ℝ} {f : ℂ → ℂ}

def character (b : Bool) : ℂ := if b then -1 else 1

def oddKernel (b : Bool) (z : ℂ) : ℂ :=
  (2:ℂ)⁻¹ * ((z-1)⁻¹ - character b * (z-(-1))⁻¹)

def oddRate (b : Bool) (R : ℝ) : ℝ :=
  (if b then R else 1) / (R^2-1)

theorem circle_minus (hr : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    (∫ θ, (circleMap 0 R θ - (-1))⁻¹ * f (circleMap 0 R θ) ∂angleLaw) =
      -((2 * Real.pi : ℝ) : ℂ) * (f (-1) - f 0) := by
  have h₁ : (-1:ℂ) ∈ ball (0:ℂ) R := by simpa [mem_ball] using hr
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self (by linarith)
  have h := circleIntegral.integral_sub (kernel_integrable hr hf h₁)
    (kernel_integrable hr hf h₀)
  rw [hf.circleIntegral_sub_inv_smul h₁,hf.circleIntegral_sub_inv_smul h₀,
    circleIntegral,intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with θ
    have hz : ‖circleMap 0 R θ‖ = R := (norm_circleMap_zero _ _).trans
      (abs_of_pos (by linarith))
    have hn : circleMap 0 R θ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hm : circleMap 0 R θ - (-1) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      rw [e,norm_neg,norm_one] at hz
      exact hr.ne hz
    simp only [deriv_circleMap,smul_eq_mul,sub_zero]
    rw [sub_neg_eq_add] at hm ⊢
    field_simp [hn,hm]
    ring
  · simp only [smul_eq_mul,ofReal_mul,ofReal_ofNat]
    ring

theorem weighted_circle (hr : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (b : Bool) :
    (∫ θ, oddKernel b (circleMap 0 R θ) * f (circleMap 0 R θ) ∂angleLaw) =
      ((2 * Real.pi : ℝ) : ℂ) * ((2:ℂ)⁻¹ *
        ((f 1 - f 0) + character b * (f (-1) - f 0))) := by
  have hi (w : ℂ) (hw : w ∈ ball (0:ℂ) R) :
      Integrable (fun θ => (circleMap 0 R θ - w)⁻¹ * f (circleMap 0 R θ)) angleLaw := by
    have hg := (continuous_circleMap_inv hw).mul
      ((hf.continuousOn.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 R)
        (circleMap_mem_sphere _ (by linarith : 0 ≤ R)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hg.intervalIntegrable 0 (2 * Real.pi))
  have h₁ := hi 1 (by simpa [mem_ball] using hr)
  have h₂ := hi (-1) (by simpa [mem_ball] using hr)
  simp only [oddKernel,mul_assoc,sub_mul]
  rw [integral_const_mul,integral_sub h₁ (h₂.const_mul _), integral_const_mul,secant hr hf,
    circle_minus hr hf]
  ring

theorem oddRate_nonneg (hr : 1 < R) (b : Bool) : 0 ≤ oddRate b R := by
  have h : 0 < R^2-1 := by nlinarith
  have h' : 0 < R := by linarith
  unfold oddRate
  split <;> positivity

theorem oddRate_sum (hr : 1 < R) : oddRate false R + oddRate true R = (R-1)⁻¹ := by
  have h : 0 < R^2-1 := by nlinarith
  have h' : 0 < R-1 := by linarith
  simp only [oddRate,Bool.false_eq_true,if_false,if_true]
  field_simp
  ring

end Monitoring.Bond