import Monitoring.Shell
import Monitoring.Records

open Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {ι Ω : Type*} [Fintype ι] {b c M : ℝ}

theorem tangent_power (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c)
    {x : ℝ} (hx : 0 ≤ x) : x^b ≤ (b*(x/c) + (1-b))*c^b := by
  have h := Real.geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hb')
    (div_nonneg hx hc.le) (zero_le_one' ℝ) (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hx hc.le] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hc _)).mp h

theorem tangent_sum (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c)
    (size : Fintype.card ι ≤ M) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i^b) ≤ ((b / c)*(∑ i, x i) + M*(1-b))*c^b := by
  apply (sum_le_sum (fun i _ => tangent_power hb hb' hc (hx i))).trans
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc.le _)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right size (sub_nonneg.mpr hb'))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem expected_power_sum (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c)
    (size : Fintype.card ι ≤ M) (x : Ω → ι → ℝ)
    (hx : ∀ᵐ ω ∂P, ∀ i, 0 ≤ x ω i)
    (fin : Integrable (fun ω => ∑ i, x ω i) P)
    (fin' : Integrable (fun ω => ∑ i, x ω i ^ b) P)
    (h : (∫ ω, ∑ i, x ω i ∂P) ≤ M*c) :
    (∫ ω, ∑ i, x ω i ^ b ∂P) ≤ M*c^b := by
  have ig := fin.const_mul (b/c)
  have ic : Integrable (fun _ : Ω => M*(1-b)) P := integrable_const _
  calc
    _ ≤ ∫ ω, ((b/c)*(∑ i, x ω i) + M*(1-b))*c^b ∂P := by
      apply integral_mono_ae fin' ((ig.add ic).mul_const _)
      filter_upwards [hx] with ω hw
      exact tangent_sum hb hb' hc size (x ω) hw
    _ = ((b/c)*(∫ ω, ∑ i, x ω i ∂P)+M*(1-b))*c^b := by
      rw [integral_mul_const, integral_add ig ic, integral_const_mul]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc.le _)
      apply (add_le_add (mul_le_mul_of_nonneg_left h (div_nonneg hb.le hc.le))
        (le_refl (M*(1-b)))).trans_eq
      field_simp
      ring
end Monitoring
