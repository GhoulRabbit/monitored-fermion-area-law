import Monitoring.CovVacuum

/-! The comparison is evaluated at the physical purification. It uses
the measured occupation number for that same input. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

theorem partner_dot (Y : Matrix (Occ k) E ℂ) (hp : 0 < probabilityWeight Y)
    (a : Mode k) :
    ∑ c, corr Y a c * corr (emptyState k) a c = 1 - 2 * occupied Y a.1 := by
  simp only [vacuum_cov,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  rcases a with ⟨i,b⟩
  rw [partner,partner_corr _ hp,mul_comm (direct b),mul_assoc,← sq,direct_sq,mul_one]

theorem row_error (Y : Matrix (Occ k) E ℂ) (hp : 0 < probabilityWeight Y)
    (a : Mode k) :
    ∑ c, (corr Y a c - corr (emptyState k) a c)^2 ≤ 4 * occupied Y a.1 := by
  simp_rw [sub_sq,mul_assoc (2:ℝ)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,partner_dot _ hp,vacuum_rows]
  linarith [row_le Y a]

theorem physical_error (P : Oriented k) (Y : Matrix (Occ k) E ℂ)
    (hp : 0 < probabilityWeight Y) :
    distanceSq Y (reference P) ≤ 8 * excitations P Y := by
  have h : 0 < probabilityWeight (aligned P Y) := by rwa [aligned_weight]
  rw [← distance_frame P,reference_frame,distanceSq]
  refine (sum_le_sum fun a _ => row_error (aligned P Y) h a).trans_eq ?_
  rw [← mul_sum]
  simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,occupied_sum]
  ring

theorem cut_error {I J : Type*} [Fintype I] [Fintype J]
    (P : Oriented k) (Y : Matrix (Occ k) E ℂ) (hp : 0 < probabilityWeight Y)
    (a : I ↪ Mode k) (b : J ↪ Mode k) :
    ∑ i, ∑ j, (corr (reference P) (a i) (b j) - corr Y (a i) (b j))^2 ≤
      8 * excitations P Y := by
  let d := fun i j => (corr Y i j - corr (reference P) i j)^2
  have le : ∀ i, (∑ j, d i (b j)) ≤ ∑ j, d i j := by
    intro i
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)
  simp_rw [← neg_sub (corr Y _ _),neg_sq]
  refine le_trans (sum_le_sum fun i _ => le (a i)) ?_
  have e : (∑ i, ∑ j, d (a i) j) = ∑ i ∈ univ.map a, ∑ j, d i j := by rw [sum_map]
  rw [e]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => sum_nonneg fun j _ => sq_nonneg _)).trans (physical_error P Y hp)

end Monitoring.Covariance
