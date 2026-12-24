import Monitoring.ClipPurify
import Monitoring.RenyiBound

/-! The occupation-to-entropy comparison for orders at most one half. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J E ι : Type*} [Fintype D] [Fintype J] [Fintype E] [Fintype ι]
  [DecidableEq D] {b : ℝ}

theorem power_positive (b : ℝ) {M : Matrix D J ℂ} (h : ∑ i, values M i = 1) :
    0 < schmidtPower (2*b) M := by
  rw [power_eq]
  exact power_sum_pos (posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg h b

theorem entropy_eq (hu : b ≤ 1/2) (M : Matrix D J ℂ) :
    spectralRenyi b (values M) = Real.log (schmidtPower (2*b) M) / (1-b) := by
  rw [spectralRenyi,if_neg (by linarith : b ≠ 1),power_eq]
  rfl

theorem entropy_cost {N : Matrix D E ℂ} {M : Matrix D J ℂ} {t : ℝ}
    (hu : b ≤ 1/2) (hn : ∑ i, values N i = 1)
    (cost : schmidtPower (2*b) N ≤ t * schmidtPower (2*b) M) :
    0 < t ∧ spectralRenyi b (values N) ≤
        spectralRenyi b (values M) + Real.log t / (1-b) := by
  have hp := power_positive b hn
  have hz := hp.trans_le cost
  have ht := pos_of_mul_pos_left hz (power_nn _ _)
  have hm := pos_of_mul_pos_right hz ht.le
  refine ⟨ht,?_⟩
  rw [entropy_eq hu,entropy_eq hu,← add_div,add_comm,← Real.log_mul ht.ne' hm.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log hp cost) (by linarith)

variable [DecidableEq J]

theorem sum_cost (hb : 0 < b) (hu : b ≤ 1/2)
    (M : Matrix D J ℂ) (s : Finset ι → List (Split D J)) (v : Finset ι → E → ℂ)
    (len : ∀ I, (s I).length = I.card)
    (hn : ∑ i, values (purify M s v) i = 1) :
    0 < loss b (fun I => weight (v I)) ∧
      spectralRenyi b (values (purify M s v)) ≤ spectralRenyi b (values M) +
        Real.log (loss b (fun I => weight (v I))) / (1-b) :=
  entropy_cost hu hn (power_purify hb hu M s v len)

end Monitoring.Clip
