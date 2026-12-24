import Monitoring.FlipPair

/-! The same row estimate bounds the larger of the excitation count
and the sum of singular ratios, record by record. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped symmDiff
variable {k : ℕ} {E : Type*} [Fintype E] {s : ℝ} {t : Data k}

def excitations (P : Oriented k) (Y : Matrix (Occ k) E ℂ) : ℝ :=
  (∑ J, (J.card : ℝ) * probabilities P Y J) / probabilityWeight Y

theorem excitation_nn (P : Oriented k) (Y : Matrix (Occ k) E ℂ) :
    0 ≤ excitations P Y :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) (Clip.weight_nn _))
    (Monitoring.weight_nn _)

theorem excitation_le (P : Oriented k) (Y : Matrix (Occ k) E ℂ) :
    excitations P Y ≤ k := by
  rcases (Monitoring.weight_nn Y).eq_or_lt with h|h
  · simp [excitations,← h]
  rw [excitations,div_le_iff₀ h,← probabilities_sum P,mul_sum]
  refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_right ?_ (Clip.weight_nn _)
  have hj : J.card ≤ k := by simpa using (card_le_univ J)
  exact_mod_cast hj

theorem ratio_le (t : Data k) : ∑ i, ratios t i ≤ (k:ℝ) := by
  calc
    _ ≤ ∑ _i : Fin k, (1:ℝ) := sum_le_sum fun i _ => (t.2.2 i).property.2
    _ = _ := by simp

theorem count_price {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) :
    probabilityWeight (K * X) * excitations t.1 (K * X) ≤ (occupation s t X).count := by
  have e : (∑ J, (J.card:ℝ) * probabilities t.1 (K * X) J) =
      (occupation s t X).count := by
    rw [Modes.count]
    refine sum_congr rfl fun J _ => ?_
    simp only [Modes.mass,occupation,ratios,probabilities,rows_normal eq,weight_factor,
      mul_pow,singularProduct,← Finset.prod_pow]
    ring
  rw [excitations,e]
  by_cases h : probabilityWeight (K * X) = 0
  · rw [h,zero_mul]
    exact sum_nonneg fun J _ => mul_nonneg (by positivity) ((occupation s t X).nonneg J)
  exact le_of_eq (mul_div_cancel₀ _ h)

def larger (t : Data k) (Y : Matrix (Occ k) E ℂ) :=
  max (excitations t.1 Y) (∑ i, ratios t i)

theorem larger_nn (t : Data k) (Y : Matrix (Occ k) E ℂ) :
    0 ≤ larger t Y := (excitation_nn _ _).trans (le_max_left _ _)

theorem larger_le (t : Data k) (Y : Matrix (Occ k) E ℂ) :
    larger t Y ≤ k := max_le (excitation_le _ _) (ratio_le _)

theorem larger_price {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) :
    probabilityWeight (K * X) * larger t (K * X) ≤
      (∑ a, radius (coupling K (X * Xᴴ) a)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)]
  refine le_trans ?_ (toggle_pair (occupation s t X) (transfer t.1 t.2.1)
    (coupling K (X * Xᴴ)) (transfer_unit _ _) (flip_pair eq X))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [larger,mul_max_of_nonneg _ _ (Monitoring.weight_nn _),occupation_density eq]
  exact max_le_max (count_price eq X) le_rfl

end Monitoring.Sector
