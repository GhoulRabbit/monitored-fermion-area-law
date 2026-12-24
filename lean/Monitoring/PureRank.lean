import Monitoring.CovMain

/-! The left frame of an operator supported on a single input
column identifies its state even if the other ratios vanish. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

def injected (X : Matrix (Occ k) Unit ℂ) := X * (emptyState k)ᴴ

theorem injected_zero {X : Matrix (Occ k) Unit ℂ} (h : injected X = 0) : X = 0 := by
  ext I j
  cases j
  have h' := congrArg (fun M : Mat k => M I ∅) h
  simpa [injected,emptyState,Matrix.mul_apply] using h'

theorem concentrated {X : Matrix (Occ k) Unit ℂ}
    {s : ℂ} {t : Data k} (he : injected X = s • normal chainMajorana t) :
    ∃ c : ℂ, X = c • reference t.1 := by
  by_cases hs : s = 0
  · rw [hs,zero_smul] at he
    exact ⟨0,by rw [injected_zero he,zero_smul]⟩
  have he' : aligned t.1 X * ((emptyState k)ᴴ * matrixOf t.2.1) =
      s • occDiag t.2.2 := by
    rw [aligned,← Matrix.mul_assoc,Matrix.mul_assoc (matrixOf t.1)ᴴ,
      ← injected,he]
    change (matrixOf t.1)ᴴ * (s • (matrixOf t.1 * occDiag t.2.2 * (matrixOf t.2.1)ᴴ)) *
      matrixOf t.2.1 = _
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      Matrix.mul_assoc (matrixOf t.1 * _),Matrix.mul_eq_one_comm.mp (unitOf _),
      Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (unitOf _),Matrix.one_mul]
  let b := ((emptyState k)ᴴ * matrixOf t.2.1) () ∅
  have hj (I : Occ k) : aligned t.1 X I () * b = if I = ∅ then s else 0 := by
    have g := congrArg (fun M : Mat k => M I ∅) he'
    change (aligned t.1 X * ((emptyState k)ᴴ * matrixOf t.2.1)) I ∅ = (s • occDiag t.2.2) I ∅ at g
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul] at g
    by_cases h : I = ∅
    · subst I
      simpa only [b,occDiag,diagonal_apply_eq,prod_empty,mul_one,if_true] using g
    simpa only [b,occDiag,diagonal_apply_ne _ h,mul_zero,h,if_false] using g
  have hb : b ≠ 0 := by
    intro h
    exact hs (by simpa [h] using (hj ∅).symm)
  let c := aligned t.1 X ∅ ()
  have hc : aligned t.1 X = c • emptyState k := by
    ext I j
    cases j
    by_cases h : I = ∅
    · simp [emptyState,h,c]
    have e := (mul_eq_zero.mp ((hj I).trans (if_neg h))).resolve_right hb
    simp [emptyState,h,e]
  refine ⟨c,?_⟩
  have e := congrArg (fun Y : Matrix (Occ k) Unit ℂ => matrixOf t.1 * Y) hc
  simpa only [aligned,← Matrix.mul_assoc,unitOf,Matrix.one_mul,Matrix.mul_smul,reference] using e

end Monitoring.Pure
