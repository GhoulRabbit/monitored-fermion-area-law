import Monitoring.CovProduct

/-! Entropy at order one. The product identity for x log x also
holds when a mode has zero occupation probability. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


def xlog (x : ℝ) := x * Real.log x

theorem xlog_mul (x y : ℝ) : xlog (x*y) = xlog x * y + x * xlog y := by
  by_cases hx : x = 0
  · simp [xlog,hx]
  by_cases hy : y = 0
  · simp [xlog,hy]
  simp only [xlog,Real.log_mul hx hy]
  ring

theorem xlog_sum (q : Fin k → ℝ) (hq : ∀ i, 0 < q i) (s : Finset (Fin k)) (c : ℝ) :
    (∑ J ∈ s.powerset, xlog (diagonalWeight (c * ∏ i ∈ s, q i)
      (fun i => odds (q i)) J)) =
      xlog c + c * ∑ i ∈ s, (xlog (q i) + xlog (1-q i)) := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [diagonalWeight]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,← mul_assoc]
    have e : (∑ J ∈ s.powerset, xlog (diagonalWeight (c*q i * ∏ j ∈ s, q j)
          (fun j => odds (q j)) (insert i J))) =
          ∑ J ∈ s.powerset, xlog (diagonalWeight (c*(1-q i) * ∏ j ∈ s, q j)
            (fun j => odds (q j)) J) := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [diagonalWeight,diagonalWeight,Finset.prod_insert (not_mem_mono (mem_powerset.mp hJ) hi)]
      have g : odds (q i) * q i = 1-q i := div_mul_cancel₀ _ (hq i).ne'
      congr 1
      rw [← g]
      ring
    rw [e,ih,ih,xlog_mul c (q i),xlog_mul c (1-q i)]
    ring

theorem vacuum_one (m n : ℕ) (P : Oriented (m+n)) :
    spectralRenyi 1 (values (state m n P)) = entropy 1 (part_herm m n P).eigenvalues := by
  obtain ⟨X,q,ho,he⟩ := paired_axes (shift_paired m n P)
  obtain ⟨c,_,hf⟩ := weights_of_axes P ho he
  have hq (i : Fin m) : 0 < q i := lt_of_lt_of_le (by norm_num) (he i).1
  have hn : ∑ J : Occ m, diagonalWeight c (fun i => odds (q i)) J = 1 := by
    rw [← show ∑ j, values (state m n P) j =
        ∑ J, diagonalWeight c (fun i => odds (q i)) J from hf id]
    exact (weight_sum _).symm.trans (slab_one m n P ∅)
  have h := hf xlog
  have hg := xlog_sum q hq univ 1
  rw [Finset.powerset_univ,one_mul,one_mul,show xlog 1 = 0 by simp [xlog],zero_add] at hg
  rw [scale_value q hq hn,hg] at h
  rw [plane_entropy (part_herm m n P) (part_flip m n P) ho (fun i => (he i).2.2),
    spectralRenyi,if_pos rfl]
  simp only [binary,if_pos rfl,if_true,sum_neg_distrib]
  exact congrArg Neg.neg h

theorem vacuum_all (m n : ℕ) (P : Oriented (m+n)) (b : ℝ) :
    spectralRenyi b (values (state m n P)) = entropy b (part_herm m n P).eigenvalues := by
  by_cases he : b = 1
  · exact he.symm ▸ vacuum_one m n P
  exact vacuum_identity m n P he

end Monitoring.Covariance
