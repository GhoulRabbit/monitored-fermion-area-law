import RefineSimBase

/-! # Linear budgets for the individual affine pulses. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {a b t : ℝ} [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]

theorem ito_mean (P : Channel k) {u v : ℝ} (h : u ≤ v) (i j : Occ k) :
    ‖(∫ x, P.euler u v (whiteStep (v-u) x) i j ∂white) - (1:Mat k) i j‖ ≤ P.bound*(v-u) := by
  let z := fun x r => itoValue P.w P.a ((P.coeff u v).value r) (v-u) (whiteStep (v-u) x)
  have hi (r : Occ k) : Integrable (fun x => z x r) white :=
    (integrable_const _).add ((delta_integrable _).const_mul _)
  unfold Channel.euler itoPulse
  rw [(rotate_integral (z:=z) (P.coeff u v).U hi i j).2]
  refine rotate_bound_mean (P.coeff u v).right (fun r => ?_) i j
  let b := (P.coeff u v).value r
  change ‖(∫ x, 1 + itoDrift P.w P.a b * ((v-u:ℝ):ℂ) +
    (P.w * b) * delta (v-u) x ∂white) - 1‖ ≤ _
  rw [integral_add (integrable_const _) ((delta_integrable _).const_mul _),integral_const_mul,
    delta_mean,mul_zero,add_zero,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,add_sub_cancel_left]
  apply le_of_sq_le_sq _ (mul_nonneg P.bound_nonneg (sub_nonneg.mpr h))
  rw [mul_pow]
  exact drift_quadratic P.w P.a (sub_nonneg.mpr h) ((P.coeff u v).bound r)

theorem ito_order (P : Channel k) {u v T : ℝ} (h : u ≤ v) (ht : v-u ≤ T) :
    FirstOrder white (fun x => P.pulse u v (whiteStep (v-u) x))
      (fun x => P.euler u v (whiteStep (v-u) x)) (v-u) (baseCost P T) := by
  have hx := sub_nonneg.mpr h
  have hz := hx.trans ht
  have hb := P.bound_nonneg
  have hp := ito_estimate (sub_nonneg.mpr h) (P.coeff u v) P.w P.a
  have he : P.bound ≤ baseCost P T := by
    unfold baseCost
    nlinarith [mul_nonneg (sq_nonneg P.bound) hz]
  refine ⟨hb.trans he,hp.mono ?_,(spectral_near (P.coeff u v).left (P.coeff u v).right
    hx P.w P.a (P.coeff u v).bound).mono (mul_le_mul_of_nonneg_right he hx),fun i j => ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change 4*P.bound^2 ≤ baseCost P T
    unfold baseCost
    nlinarith [mul_nonneg (sq_nonneg P.bound) hz]
  apply (small_of_moment hp (ito_mean P h) i j).mono
  change 4 * P.bound^2 * (v-u)^2 + P.bound*(v-u) ≤ baseCost P T * (v-u)
  unfold baseCost
  nlinarith only [mul_nonneg hb hx,mul_nonneg (sq_nonneg P.bound) hx,
    mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg P.bound) hx)]


end Monitoring.Refine
