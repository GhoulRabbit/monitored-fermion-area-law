import Monitoring.CovSite

/-! In the vacuum each real covariance row saturates its norm on the
paired generator. The other entries must vanish. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

def emptyState (k : ℕ) : Matrix (Occ k) Unit ℂ :=
  Matrix.of fun J _ => if J = ∅ then 1 else 0

def reference (P : Oriented k) := matrixOf P * emptyState k

theorem reference_frame (P : Oriented k) : aligned P (reference P) = emptyState k := by
  rw [aligned,reference,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (unitOf P),Matrix.one_mul]

theorem empty_weight (J : Occ k) :
    rowWeight (emptyState k) J = if J = ∅ then 1 else 0 := by
  by_cases h : J = ∅ <;> simp [rowWeight,emptyState,Clip.weight,h]

theorem empty_one (k : ℕ) : probabilityWeight (emptyState k) = 1 := by
  have h : ∑ J, rowWeight (emptyState k) J = probabilityWeight (emptyState k) :=
    (weight_rows _).symm
  rw [← h]
  simp [empty_weight]

theorem empty_occ (i : Fin k) : occupied (emptyState k) i = 0 := by
  rw [occupied,empty_one,div_one]
  apply sum_eq_zero
  intro J _
  by_cases h : J = ∅ <;> simp [h,empty_weight]

def partner (a : Mode k) : Mode k := (a.1,!a.2)

theorem vacuum_cov (a c : Mode k) :
    corr (emptyState k) a c = if c = partner a then direct a.2 else 0 := by
  have h : corr (emptyState k) a (partner a) = direct a.2 := by
    rcases a with ⟨i,b⟩
    rw [partner,partner_corr _ (by rw [empty_one]; norm_num),empty_occ]
    ring
  split
  next e => rw [e,h]
  next e =>
    have le := (sum_le_sum_of_subset_of_nonneg
      (subset_univ ({c, partner a} : Finset (Mode k)))
      (f := fun j => (corr (emptyState k) a j)^2)
      (fun j _ _ => sq_nonneg _)).trans (row_le (emptyState k) a)
    rw [sum_insert (by simpa using e),sum_singleton,h,direct_sq] at le
    nlinarith

theorem vacuum_rows (a : Mode k) : ∑ c, (corr (emptyState k) a c)^2 = 1 := by
  simp [vacuum_cov,ite_pow,direct_sq]

end Monitoring.Covariance
