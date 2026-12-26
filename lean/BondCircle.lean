import Mathlib.Analysis.Complex.CauchyIntegral

/-! One mixed difference without a Taylor series. On the circle the
Cauchy kernels at one and zero combine to a single factor 1/(z-1). -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Metric Complex Real
open scoped Real
variable {R : ℝ} {f : ℂ → ℂ}

def angleLaw := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))

theorem kernel_integrable (hr : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    CircleIntegrable (fun z => (z - w)⁻¹ • f z) 0 R := by
  apply ContinuousOn.circleIntegrable (by linarith : 0 ≤ R)
  refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).smul
    (hf.continuousOn.mono sphere_subset_closedBall)
  intro z hz
  change z - w ≠ 0
  apply sub_ne_zero.mpr
  intro e
  subst z
  exact (mem_ball.mp hw).ne (mem_sphere.mp hz)

theorem secant (hr : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    (∫ θ, (circleMap 0 R θ - 1)⁻¹ * f (circleMap 0 R θ) ∂angleLaw) =
      ((2 * Real.pi : ℝ) : ℂ) * (f 1 - f 0) := by
  have h₁ : (1:ℂ) ∈ ball (0:ℂ) R := by simpa [mem_ball] using hr
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self (by linarith)
  have h := circleIntegral.integral_sub (kernel_integrable hr hf h₁)
    (kernel_integrable hr hf h₀)
  rw [hf.circleIntegral_sub_inv_smul h₁,hf.circleIntegral_sub_inv_smul h₀,
    circleIntegral,intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with θ
    have hz : ‖circleMap 0 R θ‖ = R := (norm_circleMap_zero _ _).trans
      (abs_of_pos (by linarith))
    have hn : circleMap 0 R θ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hm : circleMap 0 R θ - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      rw [e,norm_one] at hz
      exact hr.ne hz
    simp only [deriv_circleMap,smul_eq_mul,sub_zero]
    field_simp
    ring
  · simp only [smul_eq_mul,ofReal_mul,ofReal_ofNat]
    ring

end Monitoring.Bond
