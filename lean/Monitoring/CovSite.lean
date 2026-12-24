import Monitoring.CovFrame

/-! Paired entries of the covariance record the occupation at a site. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open scoped symmDiff

def direct (b : Bool) : ℝ := if b then -1 else 1

theorem direct_sq (b : Bool) : (direct b)^2 = 1 := by cases b <;> norm_num [direct]

theorem partner_entry (i : Fin k) (b : Bool) (J : Occ k) (M : Mat k) :
    (chainMajorana (i,b) * chainMajorana (i,!b) * M) J J =
      ((direct b : ℂ) * Complex.I * siteSign i J) * M J J := by
  rw [Matrix.mul_assoc,single_row,single_row]
  have e : (J ∆ {i}) ∆ {i} = J := by simp
  have h : jwSign i J ^ 2 = 1 := by rw [sq,jw_square]
  cases b <;>
    simp [amplitude,sign_toggle_self,jw_flip,direct,e] <;> ring_nf <;> simp [h]

def rowWeight (Y : Matrix (Occ k) E ℂ) (J : Occ k) := Clip.weight (fun j => Y J j)
def occupied (Y : Matrix (Occ k) E ℂ) (i : Fin k) :=
  (∑ J, if i ∈ J then rowWeight Y J else 0) / probabilityWeight Y

theorem diag_value (Y : Matrix (Occ k) E ℂ) (J : Occ k) :
    (Y * Yᴴ) J J = (rowWeight Y J : ℂ) := by
  rw [rowWeight,Clip.weight,mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,mul_comm,Complex.ofReal_pow]
  exact Complex.conj_mul' _

theorem partner_corr (Y : Matrix (Occ k) E ℂ) (hp : 0 < probabilityWeight Y)
    (i : Fin k) (b : Bool) :
    corr Y (i,b) (i,!b) = direct b * (1 - 2 * occupied Y i) := by
  have eff (J : Occ k) :
      ((chainMajorana (i,b) * chainMajorana (i,!b) * (Y * Yᴴ)) J J).im =
        direct b * (rowWeight Y J - 2 * (if i ∈ J then rowWeight Y J else 0)) := by
    rw [partner_entry,diag_value]
    by_cases h : i ∈ J <;> simp [siteSign,h]
    ring
  have den : ∑ J, rowWeight Y J = probabilityWeight Y := (weight_rows Y).symm
  rw [corr,Matrix.trace,Complex.im_sum]
  simp only [Matrix.diag_apply,eff,← mul_sum,sum_sub_distrib,den,occupied]
  field_simp

theorem occupied_sum (P : Oriented k) (Y : Matrix (Occ k) E ℂ) :
    ∑ i, occupied (aligned P Y) i = excitations P Y := by
  simp only [occupied,aligned_weight,excitations,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter]
  simp [rowWeight,aligned,probabilities]
  exact Or.inl rfl

end Monitoring.Covariance
