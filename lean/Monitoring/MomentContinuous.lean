import Monitoring.HistoryMoment
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Symmetric continuous statistics from moments on the unit interval. -/
noncomputable section
namespace Monitoring
open Finset Filter Topology MeasureTheory Real

variable {D Ω : Type*} [Fintype D] [MeasurableSpace Ω] {x : Ω → D → ℝ}

theorem polynomial_statistic (hm : ∀ n : ℕ, Measurable (fun ω => ∑ i, (x ω i)^n))
    (p : Polynomial ℝ) : Measurable (fun ω => ∑ i, p.eval (x ω i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,sum_add_distrib]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial,← Finset.mul_sum]
    exact measurable_const.mul (hm n)

/-- No ordering or measurability of the individual coordinates is assumed. -/
theorem continuous_statistic
    (hx : ∀ ω i, x ω i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ n : ℕ, Measurable (fun ω => ∑ i, (x ω i)^n))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Measurable (fun ω => ∑ i, f (x ω i)) := by
  choose P hP using fun n : ℕ => exists_polynomial_near_of_continuousOn 0 1 f hf
    (1/((n : ℝ)+1)) (by positivity)
  apply measurable_of_tendsto_metrizable (f := fun n ω => ∑ i, (P n).eval (x ω i))
    (fun n => polynomial_statistic hm (P n))
  apply tendsto_pi_nhds.mpr
  intro ω
  apply tendsto_finset_sum
  intro i _
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq]
  exact (hP n _ (hx ω i)).le

theorem measurable_spectral_renyi
    (hx : ∀ ω i, x ω i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ n : ℕ, Measurable (fun ω => ∑ i, (x ω i)^n))
    {a : ℝ} (ha : 0 ≤ a) : Measurable (fun ω => spectralRenyi a (x ω)) := by
  by_cases h : a = 1
  · simp only [spectralRenyi,if_pos h]
    exact (continuous_statistic hx hm Real.continuous_mul_log.continuousOn).neg
  simp only [spectralRenyi,if_neg h]
  exact (continuous_statistic hx hm (Real.continuous_rpow_const ha).continuousOn).log.div_const _

end Monitoring
