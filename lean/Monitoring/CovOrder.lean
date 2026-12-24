import Monitoring.CovCompare

/-! Reduction of every positive order to at most one half.
The zero-weight convention is compatible with both bounds. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {s : Ω → ℝ} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b T H : ℝ}

theorem trajectory_nn {a : ℝ} (ha : 0 < a) (Z : Matrix (Occ k) E ℂ) :
    0 ≤ trajectoryEntropy a Z := by
  let p := fun i => coefficients Z i / probabilityWeight Z
  have hu (i : Occ k) : p i ∈ Set.Icc (0:ℝ) 1 := normalized_mem_unit Z i
  change 0 ≤ spectralRenyi a p
  rw [spectralRenyi]
  split
  · apply neg_nonneg.mpr
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu i).1
      (Real.log_nonpos (hu i).1 (hu i).2)
  next h =>
    by_cases z : probabilityWeight Z = 0
    · simp [p,z,Real.zero_rpow ha.ne']
    have hp : ∑ i, p i = 1 := by simp only [p,← sum_div,← weight_sum,div_self z]
    rcases lt_or_gt_of_ne h with lo|hi
    · refine div_nonneg (Real.log_nonneg ?_) (sub_nonneg.mpr lo.le)
      exact hp.ge.trans (sum_le_sum fun i _ =>
        Real.self_le_rpow_of_le_one (hu i).1 (hu i).2 lo.le)
    refine div_nonneg_of_nonpos (Real.log_nonpos ?_ ?_) (sub_nonpos.mpr hi.le)
    · exact sum_nonneg fun i _ => Real.rpow_nonneg (hu i).1 a
    exact (sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (hu i).1 (hu i).2 hi.le).trans hp.le

theorem order_bound {a : ℝ} (ha : 0 < a) (Z : Matrix (Occ k) E ℂ) :
    trajectoryEntropy a Z ≤ trajectoryEntropy (min a (1/2)) Z := by
  rcases le_total a (1/2) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  by_cases z : probabilityWeight Z = 0
  · simp [trajectoryEntropy,spectralRenyi,z,Real.zero_rpow ha.ne']
  let p := fun i => coefficients Z i / probabilityWeight Z
  have hp : ∑ i, p i = 1 := by simp only [p,← sum_div,← weight_sum,div_self z]
  refine (renyi_le_half (fun i => (normalized_mem_unit Z i).1) hp h).trans_eq ?_
  change 2 * Real.log (∑ i, Real.sqrt (p i)) = spectralRenyi (1/2) p
  rw [spectralRenyi,if_neg (by norm_num : (1/2:ℝ) ≠ 1)]
  simp_rw [Real.sqrt_eq_rpow]
  ring

theorem integrated_order {a : ℝ} (ha : 0 < a) [IsFiniteMeasure ξ]
    {Z : Ω → Matrix (Occ k) E ℂ} (hz : entrywise Z) :
    (∫ ω, trajectoryEntropy a (Z ω) ∂ξ) ≤ ∫ ω, trajectoryEntropy (min a (1/2)) (Z ω) ∂ξ := by
  have hi := entropy_integrable (P:=ξ) (lt_min ha (by norm_num : (0:ℝ)<1/2)) (min_le_right _ _) hz
  refine integral_mono (hi.mono' (entrywise.entropy ha.le hz).aestronglyMeasurable ?_)
    hi (fun ω => order_bound ha (Z ω))
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (trajectory_nn ha (Z ω))]
  exact order_bound ha (Z ω)

end Monitoring.Covariance
