import BondDifference
import BondParityTest

/-! Passing from a uniform bound on circular measurements to the
integrated trace norm of the operator difference. -/
noncomputable section
namespace Monitoring.Bond
open Matrix MeasureTheory Metric
open scoped Real
variable {D Ω : Type*} [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
    {ξ : Measure Ω} [SFinite ξ] {F : ℂ → Ω → Operator D} {R M : ℝ}

theorem parity_price (b : Bool) (hr : 1 < R)
    (hm : entrywise (fun p : ℂ × Ω => F p.1 p.2))
    (hf : ∀ᵐ ω ∂ξ, ∀ i j, DifferentiableOn ℂ (fun z => F z ω i j) (closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ = R → recordPrice ξ (F z) M) :
    recordPrice ξ (fun ω => parityBond b (fun z => F z ω)) (oddRate b R * M) := by
  have he (z : ℂ) : entrywise (F z) := hm.precompose (measurable_const.prodMk measurable_id)
  have hx : entrywise (fun ω => parityBond b (fun z => F z ω)) := by
    intro i j
    simp only [parityBond,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    exact measurable_const.mul (((he 1 i j).sub (he 0 i j)).add
      (measurable_const.mul ((he (-1) i j).sub (he 0 i j))))
  let g := fun p : ℝ × Ω => schmidtSum (F (circleMap 0 R p.1) p.2)
  have hg : Measurable g := measurable_schmidt (hm.precompose
    (((measurable_circleMap 0 R).comp measurable_fst).prodMk measurable_snd))
  have hM : Integrable (fun _ : ℝ => M) angleLaw := integrable_const _
  obtain ⟨hi,hj⟩ := integrated_fresh (η:=ξ) hg (fun _ => schmidt_nonneg _) hM
    (fun θ => (hb _ ((norm_circleMap_zero _ _).trans (abs_of_pos (by linarith)))).2)
  rw [integral_prod_symm _ hi,integral_const,angle_volume,smul_eq_mul] at hj
  let c := oddRate b R / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg (oddRate_nonneg hr b) Real.two_pi_pos.le
  have ha : ∀ᵐ ω ∂ξ, schmidtSum (parityBond b (fun z => F z ω)) ≤
      c * ∫ θ, g (θ,ω) ∂angleLaw := by
    filter_upwards [hf,hi.prod_left_ae] with ω hω h'
    have e := parity_increment (F:=fun z => F z ω) hr b hω h'
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.two_pi_pos,mul_comm]
    exact e
  have hu := hi.integral_prod_right.const_mul c
  have hw : Integrable (fun ω => schmidtSum (parityBond b (fun z => F z ω))) ξ := by
    apply hu.mono' (measurable_schmidt hx).aestronglyMeasurable
    filter_upwards [ha] with ω hh
    rw [Real.norm_of_nonneg (schmidt_nonneg _)]
    exact hh
  refine ⟨hx,hw,(integral_mono_ae hw hu ha).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hj hc).trans_eq
  unfold c
  have hp := Real.two_pi_pos
  field_simp
  ring

end Monitoring.Bond