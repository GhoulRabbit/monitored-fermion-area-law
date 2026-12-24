import Monitoring.CovWeights
import Monitoring.CovCompare
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The entropy of the selected column. Normalization fixes the common
scale of its 2^m weights, including cases with zero weight. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


theorem weight_factorize (r : Fin k → ℝ) (c : ℝ) :
    ∑ J : Occ k, diagonalWeight c r J = c * ∏ i, (1 + r i) := by
  rw [prod_one_add,Finset.powerset_univ,Finset.mul_sum]
  rfl

theorem scale_value (q : Fin k → ℝ) (hq : ∀ i, 0 < q i) {c : ℝ}
    (hn : ∑ J : Occ k, diagonalWeight c (fun i => odds (q i)) J = 1) :
    c = ∏ i, q i := by
  have h (i : Fin k) : (1 + odds (q i))*q i = 1 := by
    rw [odds,add_mul,div_mul_cancel₀ _ (hq i).ne',one_mul]
    ring
  rw [weight_factorize] at hn
  have e := congrArg (fun a => a * ∏ i, q i) hn
  simp only [mul_assoc,← Finset.prod_mul_distrib,h,prod_const_one,mul_one,one_mul] at e
  exact e

theorem weighted_powers (q : Fin k → ℝ) (hq : ∀ i, 0 < q i) (hu : ∀ i, q i ≤ 1)
    (b : ℝ) :
    (∑ J : Occ k, (diagonalWeight (∏ i, q i) (fun i => odds (q i)) J)^b) =
      ∏ i, ((q i)^b + (1-q i)^b) := by
  let r := fun i => odds (q i)
  have hr (i : Fin k) : 0 ≤ r i := div_nonneg (sub_nonneg.mpr (hu i)) (hq i).le
  have ht := Finset.prod_nonneg (s:=univ) (f:=q) (fun i _ => (hq i).le)
  have split (J : Occ k) :
      (diagonalWeight (∏ i, q i) r J)^b =
        diagonalWeight (∏ i, (q i)^b) (fun i => (r i)^b) J := by
    rw [diagonalWeight,Real.mul_rpow ht (Finset.prod_nonneg fun i _ => hr i),
      ← Real.finset_prod_rpow _ _ (fun i _ => hr i) b,
      ← Real.finset_prod_rpow _ q (fun i _ => (hq i).le) b]
    rfl
  change (∑ J : Occ k, (diagonalWeight (∏ i, q i) r J)^b) = _
  simp_rw [split]
  rw [weight_factorize,← prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_add,mul_one,← Real.mul_rpow (hq i).le (hr i)]
  have e : q i * r i = 1 - q i := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (hq i).ne'
  rw [e]

theorem vacuum_identity (m n : ℕ) (P : Oriented (m+n)) {b : ℝ} (hne : b ≠ 1) :
    spectralRenyi b (values (state m n P)) = entropy b (part_herm m n P).eigenvalues := by
  obtain ⟨X,q,ho,he⟩ := paired_axes (shift_paired m n P)
  obtain ⟨c,_,hf⟩ := weights_of_axes P ho he
  have hq (i : Fin m) : 0 < q i := lt_of_lt_of_le (by norm_num) (he i).1
  have hu (i : Fin m) := (he i).2.1
  have hn : ∑ J : Occ m, diagonalWeight c (fun i => odds (q i)) J = 1 := by
    rw [← show ∑ j, values (state m n P) j =
        ∑ J, diagonalWeight c (fun i => odds (q i)) J from hf id]
    exact (weight_sum _).symm.trans (slab_one m n P ∅)
  have h := hf (fun x => x^b)
  rw [scale_value q hq hn,weighted_powers q hq hu] at h
  have hnz (i : Fin m) : (q i)^b + (1-q i)^b ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hq i) b)
      (Real.rpow_nonneg (sub_nonneg.mpr (hu i)) b)).ne'
  rw [plane_entropy (part_herm m n P) (part_flip m n P) ho (fun i => (he i).2.2),
    spectralRenyi,if_neg hne,h,Real.log_prod _ _ (fun i _ => hnz i),Finset.sum_div]
  simp only [binary,if_neg hne]

theorem vacuum_valid (m n : ℕ) {b : ℝ} (hne : b ≠ 1) : vacuumFormula m n b :=
  fun P => (vacuum_identity m n P hne).le

end Monitoring.Covariance
