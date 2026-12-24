import Monitoring.SectorMix
import Monitoring.ClipNorm

/-! Sum of squared Hilbert-Schmidt norms in one degree. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
variable {k : ℕ} {D E V : Type*} [Fintype D] [Fintype E] [Fintype V] [DecidableEq V]

theorem multiply_weight {Q : Matrix V V ℂ} (hq : Q * Qᴴ = 1) (M : Matrix V E ℂ) :
    probabilityWeight (Q * M) = probabilityWeight M := by
  rw [probabilityWeight,probabilityWeight,conjTranspose_mul,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hq,Matrix.one_mul]

theorem mix_weight {Q : Matrix V V ℂ} (hq : Q * Qᴴ = 1) (F : V → Matrix D E ℂ) :
    (∑ i, probabilityWeight (∑ j, Q i j • F j)) = ∑ j, probabilityWeight (F j) := by
  let X : Matrix V (D × E) ℂ := Matrix.of fun i a => F i a.1 a.2
  have h := multiply_weight hq X
  simp only [weight_rows,Clip.weight,Fintype.sum_prod_type,Matrix.mul_apply,X,of_apply] at h
  simp only [weight_rows,Clip.weight,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact h

omit [Fintype E] in
theorem mix_degree (P : Oriented k) (K : Mat k) (X : Matrix (Occ k) E ℂ)
    (d : ℕ) (I : Index k) :
    (∑ J, mixWords P I J • (if J.card = d then K * word J * X else 0)) =
      if I.card = d then K * rotate P (word I) * X else 0 := by
  by_cases hi : I.card = d
  · rw [if_pos hi,rotate_expansion,Matrix.mul_sum,Matrix.sum_mul]
    apply sum_congr rfl
    intro J _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    split
    · rfl
    next hj =>
      have h : I.card ≠ J.card := by omega
      rw [mixWords_degree P I J h,zero_smul,zero_smul]
  rw [if_neg hi]
  refine sum_eq_zero ?_
  intro J _
  split
  next hj =>
    have h : I.card ≠ J.card := by omega
    rw [mixWords_degree P I J h,zero_smul]
  exact smul_zero _

theorem degree_weight (P : Oriented k) (K : Mat k) (X : Matrix (Occ k) E ℂ)
    (d : ℕ) :
    (∑ I : Index k with I.card = d, probabilityWeight (K * rotate P (word I) * X)) =
      ∑ J : Index k with J.card = d, probabilityWeight (K * word J * X) := by
  have h := mix_weight (mixWords_unit P)
    (fun J : Index k => if J.card = d then K * word J * X else 0)
  have h0 : probabilityWeight (0 : Matrix (Occ k) E ℂ) = 0 := by simp [probabilityWeight]
  simp only [mix_degree,apply_ite probabilityWeight,h0] at h
  rwa [sum_filter,sum_filter]

end Monitoring.Sector
