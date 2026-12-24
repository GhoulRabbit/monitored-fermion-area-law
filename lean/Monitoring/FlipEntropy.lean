import Monitoring.FlipTransfer
import Monitoring.MomentEntropy

/-! Uniform integrability on each finite chain, including points of
zero likelihood where the normalized spectrum is defined by division. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b T : ℝ}

theorem entropy_ceiling (hb : 0 < b) (hu : b ≤ 1/2) (Y : Matrix (Occ k) E ℂ) :
    ‖trajectoryEntropy b Y‖ ≤ Real.log (Fintype.card (Occ k)) / (1-b) := by
  let p := fun i => coefficients Y i / probabilityWeight Y
  have hd : 0 < 1-b := by linarith
  have hc : (1:ℝ) ≤ Fintype.card (Occ k) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Occ k))
  rw [trajectoryEntropy,spectralRenyi,if_neg (by linarith : b ≠ 1)]
  by_cases hw : probabilityWeight Y = 0
  · simp only [hw,div_zero,Real.zero_rpow hb.ne',sum_const_zero,Real.log_zero,zero_div,norm_zero]
    exact div_nonneg (Real.log_nonneg hc) hd.le
  have hs : ∑ i, p i = 1 := by
    simp only [p,← sum_div,← weight_sum,div_self hw]
  have lo : 1 ≤ ∑ i, p i ^ b := by
    refine hs.ge.trans (sum_le_sum fun i _ => ?_)
    have hi : p i ∈ Set.Icc (0:ℝ) 1 := normalized_mem_unit Y i
    rcases hi.1.eq_or_lt with h|h
    · rw [← h, Real.zero_rpow hb.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge h hi.2 (show b ≤ 1 by linarith)
  have up : ∑ i, p i ^ b ≤ (Fintype.card (Occ k) : ℝ) := by
    calc
      _ ≤ ∑ _i : Occ k, (1:ℝ) := sum_le_sum fun i _ =>
        Real.rpow_le_one (normalized_mem_unit Y i).1 (normalized_mem_unit Y i).2 hb.le
      _ = _ := by simp
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg lo) hd.le)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le lo) up) hd.le

theorem entropy_integrable (hb : 0 < b) (hu : b ≤ 1/2)
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Matrix (Occ k) E ℂ}
    (hm : entrywise Y) : Integrable (fun ω => trajectoryEntropy b (Y ω)) P :=
  (integrable_const _).mono' (entrywise.entropy hb.le hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => entropy_ceiling hb hu (Y ω))

theorem slab_one (m n : ℕ) (P : Oriented (m+n)) (I : Occ (m+n)) :
    probabilityWeight (slab m n (matrixOf P) I) = 1 := by
  have h : ((matrixOf P)ᴴ * matrixOf P) I I = 1 := by
    rw [Matrix.mul_eq_one_comm.mp (unitOf P),one_apply_eq]
  have e := congrArg Complex.re h
  rw [mul_apply,← Equiv.sum_comp (merge m n),Fintype.sum_prod_type] at e
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_mul',Complex.re_sum,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] at e
  rw [weight_rows]
  exact e

theorem slab_entropy (m n : ℕ) (b : ℝ) (z : Data (m+n)) :
    vacuum m n b z = trajectoryEntropy b (slab m n (matrixOf z.1) ∅) := by
  simp only [vacuum,trajectoryEntropy,slab_one,div_one]
  rfl

end Monitoring.Sector
