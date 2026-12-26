import BondMultiODE

/-! Integrating the scalar comparison. Evenness of white noise
is used after bounding the sum, so no linear term in the mesh
width's square root remains. -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Real
variable {f g h : ℝ → ℝ} {c dt : ℝ}

theorem white_reflect (f : ℝ → ℝ) : (∫ x, f (-x) ∂white) = ∫ x, f x ∂white := by
  rw [white_integral,white_integral,← integral_neg_eq_self (fun x => density x * f x) volume]
  simp only [density,neg_sq]

theorem gaussian_average (ht : 0 ≤ dt) (hn : ∀ t, 0 ≤ f t)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t)
    (hh : ∀ t, h t ≤ c^2 * f t) :
    Integrable (fun x => f (whiteStep dt x)) white ∧
    (∫ x, f (whiteStep dt x) ∂white) ≤ exp (dt*c^2/2) * f 0 := by
  obtain ⟨hi,he⟩ := gaussian_moment ht c 0
  obtain ⟨hi',he'⟩ := gaussian_moment ht (-c) 0
  simp only [add_zero,neg_sq] at hi he hi' he'
  let A := fun x => f (whiteStep dt x)
  let B := fun x => (exp (c*whiteStep dt x)+exp (-c*whiteStep dt x)) * f 0
  have hb : Integrable B white := (hi.add hi').mul_const _
  have hc : Continuous A := (continuous_iff_continuousAt.mpr
    (fun t => (df t).continuousAt)).comp (show Continuous (whiteStep dt) by
      unfold whiteStep
      fun_prop)
  have hl (x : ℝ) : A x + A (-x) ≤ B x := by
    simpa only [A,B,whiteStep,mul_neg,neg_mul] using ode_even df dg hh (whiteStep dt x)
  have hu : Integrable A white := by
    apply hb.mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hn _)]
      exact (le_add_of_nonneg_right (hn _)).trans (hl x)
  have hv : Integrable (fun x => A (-x)) white := by
    apply hb.mono' (hc.comp continuous_neg).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖A (-x)‖ ≤ B x
      rw [Real.norm_of_nonneg (hn _)]
      exact (le_add_of_nonneg_left (hn _)).trans (hl x)
  refine ⟨hu,?_⟩
  have h1 := integral_mono (hu.add hv) hb hl
  have h2 : (∫ x, A x + A (-x) ∂white) = (∫ x, A x ∂white)+(∫ x, A x ∂white) := by
    rw [integral_add hu hv,white_reflect]
  have h3 : (∫ x, B x ∂white) = (exp (dt*c^2/2)+exp (dt*c^2/2))*f 0 := by
    unfold B
    rw [integral_mul_const,integral_add hi hi',he,he']
  change (∫ x, A x + A (-x) ∂white) ≤ ∫ x, B x ∂white at h1
  rw [h2,h3] at h1
  change (∫ x, A x ∂white) ≤ _
  linarith

end Monitoring.Bond