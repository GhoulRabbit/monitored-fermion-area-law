import BondParityCircle
import BondWitness

noncomputable section
namespace Monitoring.Bond
open MeasureTheory Metric Matrix

theorem oddKernel_bound {R : ℝ} {z : ℂ} (hr : 1 < R) (hz : ‖z‖ = R) (b : Bool) :
    ‖oddKernel b z‖ ≤ oddRate b R := by
  have hm : R^2-1 ≤ ‖z^2-1‖ := by
    rw [pow_two,pow_two,← hz,← norm_mul]
    exact (sub_le_sub_left (le_of_eq (norm_one (α:=ℂ))) _).trans (norm_sub_norm_le (z*z) (1:ℂ))
  have h : 0 < R^2-1 := by nlinarith
  have hn := norm_pos_iff.mp (lt_of_lt_of_le h hm)
  have h₁ : z-1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,norm_one] at hz
    exact hr.ne hz
  have h₂ : z-(-1) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,norm_neg,norm_one] at hz
    exact hr.ne hz
  have hh : oddKernel b z = (if b then z else 1) / (z^2-1) := by
    rw [sub_neg_eq_add] at h₂
    cases b <;> simp only [oddKernel,character,sub_neg_eq_add,Bool.false_eq_true,if_true,if_false] <;>
      field_simp <;> ring
  rw [hh,norm_div,oddRate]
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,norm_one,hz] <;>
    exact div_le_div_of_nonneg_left (by linarith) h hm

variable {D : Type*} [Fintype D] [DecidableEq D]
    {R : ℝ} {F : ℂ → Operator D}

def parityBond (b : Bool) (F : ℂ → Operator D) : Operator D :=
  (2:ℂ)⁻¹ • ((F 1 - F 0) + character b • (F (-1) - F 0))

omit [Fintype D] [DecidableEq D] in
theorem parityBond_sum (F : ℂ → Operator D) :
    parityBond false F + parityBond true F = F 1 - F 0 := by
  ext a b
  simp [parityBond,character]
  ring

theorem parity_increment (hr : 1 < R) (b : Bool)
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (closedBall 0 R))
    (hi : Integrable (fun θ => schmidtSum (F (circleMap 0 R θ))) angleLaw) :
    (2 * Real.pi) * schmidtSum (parityBond b F) ≤
      oddRate b R * ∫ θ, schmidtSum (F (circleMap 0 R θ)) ∂angleLaw := by
  obtain ⟨V,hv,_,he⟩ := polar_witness (parityBond b F)
  have hs := weighted_circle hr (analytic_test hf V) b
  have hx : ((2:ℂ)⁻¹ *
      (((F 1 * Vᴴ).trace - (F 0 * Vᴴ).trace) +
        character b * ((F (-1) * Vᴴ).trace - (F 0 * Vᴴ).trace))) =
      (parityBond b F * Vᴴ).trace := by
    simp only [parityBond,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
      trace_smul,trace_add,trace_sub,smul_eq_mul]
  rw [hx,he,schmidt_trace] at hs
  have e := congrArg norm hs
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.two_pi_pos.le,
    Real.norm_of_nonneg (schmidt_nonneg _)] at e
  rw [← e,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with θ
  rw [norm_mul]
  exact mul_le_mul (oddKernel_bound hr
    ((norm_circleMap_zero _ _).trans (abs_of_pos (by linarith))) b)
      (test_norm _ hv) (norm_nonneg _) (oddRate_nonneg hr b)

end Monitoring.Bond