import TwistRecord
import SectorTwirl
import RegionFlow

/-! The full two-copy generator is invariant under the chosen orbital basis.
The rotation leaves the auxiliary coordinates untouched. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame Clip
open scoped Kronecker symmDiff
variable {k : ℕ}

theorem mixed_entry {R : Frame.Rows (Mode k) ℝ} (hr : R ∈ unitSet (Mode k) ℝ)
    (a b c d : Occ k) :
    ∑ i, realLin (R i) a b * realLin (R i) c d =
      ∑ i, chainMajorana i a b * chainMajorana i c d := by
  have e (i : Mode k) : realLin (R i) a b * realLin (R i) c d =
      ∑ u, ∑ v, ((R i u : ℂ) * (R i v : ℂ)) *
        (chainMajorana u a b * chainMajorana v c d) := by
    simp only [realLin, lin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [← Finset.sum_mul, Sector.real_orth hr, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]

theorem basis_conserved (U : Oriented k) :
    conserved (blockG univ chainMajorana) (matrixOf U) := by
  have h : blockG univ (fun i => Sector.rotate U (chainMajorana i)) =
      blockG univ chainMajorana := by
    ext ⟨a,c⟩ ⟨b,d⟩
    simp only [blockG, Matrix.sum_apply, kronecker_apply, Sector.rotate_generator]
    exact mixed_entry U.property.1.2 a b c d
  have h' := congrArg (fun M => M * (matrixOf U ⊗ₖ matrixOf U)) h
  simp only [blockG, Matrix.sum_mul, ← mul_kronecker_mul, Sector.rotate, Matrix.mul_assoc,
    Matrix.mul_eq_one_comm.mp (unitOf U), Matrix.mul_one] at h'
  rw [conserved, Commute, SemiconjBy, blockG, Matrix.mul_sum, Matrix.sum_mul]
  simp only [← mul_kronecker_mul]
  exact h'

variable {J : Type*} [DecidableEq J]
def onFirst (J : Type*) [DecidableEq J] (A : Mat k) := A ⊗ₖ (1 : Operator J)

theorem majorana_lift (u : Mode k) : majorana J u = onFirst J (chainMajorana u) := by
  ext ⟨a,j⟩ ⟨b,t⟩
  by_cases e : j = t
  · subst t
    simp [onFirst, kronecker_apply, chainMajorana, majorana, flipCopy]
  · simp [onFirst, kronecker_apply, chainMajorana, majorana, flipCopy, one_apply, e, Ne.symm e]

variable [Fintype J]

theorem lifted_conserved (J : Type*) [DecidableEq J] [Fintype J] {A : Mat k}
    (h : conserved (blockG univ chainMajorana) A) :
    conserved (regionG J univ) (onFirst J A) := by
  have h' := h.eq
  rw [blockG, Matrix.mul_sum, Matrix.sum_mul] at h'
  simp only [← mul_kronecker_mul] at h'
  rw [conserved, Commute, SemiconjBy, region_eq_block, univ_product_univ,
    blockG, Matrix.mul_sum, Matrix.sum_mul]
  simp only [majorana_lift, onFirst, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨⟨a,i⟩,⟨b,j⟩⟩ ⟨⟨c,u⟩,⟨d,v⟩⟩
  have hh := congrArg (fun M => M (a,b) (c,d)) h'
  simp only [Matrix.sum_apply, kronecker_apply] at hh ⊢
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [one_apply, hi, hj, hh]

end Monitoring.Twist
