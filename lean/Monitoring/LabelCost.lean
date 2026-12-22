import Monitoring.SchmidtTriangle
import Monitoring.SwapGates
import Mathlib.Algebra.Star.BigOperators

/-! On one occupation-difference sector a mark costs at most two. -/
noncomputable section
namespace Monitoring
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def prescribed (s : Occ k) (X : Matrix (Occ k × J) (Occ k × J) ℂ) : Prop :=
  ∀ i j, i.1 ∆ j.1 ≠ s → X i j = 0

theorem select_xor (R a c : Occ k) :
    selectPart R a c = a ∆ (R ∩ (a ∆ c)) := by
  ext i
  by_cases hr : i ∈ R <;> by_cases ha : i ∈ a <;> by_cases hc : i ∈ c <;>
    simp [selectPart,mem_symmDiff,hr,ha,hc]

theorem xor_twice (a b : Occ k) : a ∆ b ∆ b = a := by
  ext i
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [mem_symmDiff,ha,hb]

theorem xor_both (a c b : Occ k) : (a ∆ b) ∆ (c ∆ b) = a ∆ c := by
  ext i
  by_cases ha : i ∈ a <;> by_cases hc : i ∈ c <;> by_cases hb : i ∈ b <;>
    simp [mem_symmDiff,ha,hc,hb]

def flipCopy (b : Occ k) : (Occ k × J) ≃ (Occ k × J) where
  toFun u := (u.1 ∆ b,u.2)
  invFun u := (u.1 ∆ b,u.2)
  left_inv := by intro u; simp [xor_twice]
  right_inv := by intro u; simp [xor_twice]

theorem phase_isometry (R s : Occ k) :
    star (∏ j ∈ R, legPhase s j) * (∏ j ∈ R, legPhase s j) = 1 := by
  rw [star_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j ∈ s
  · simp only [legPhase,hj,if_true,bitPhase,StarMul.star_mul,star_pow,star_neg,star_one]
    rw [mul_assoc,← mul_assoc (star Complex.I),show star Complex.I * Complex.I = 1 by
      simp [Complex.star_def],one_mul,← mul_pow]
    simp
  · simp [legPhase,hj]

variable [Fintype J] [DecidableEq J]

theorem rotate_prescribed (R : Occ k) {s : Occ k}
    {X : Matrix (Occ k × J) (Occ k × J) ℂ} (hX : prescribed s X) :
    rotateSites R X = diagonal (fun _ => ∏ j ∈ R, legPhase s j) *
      X.submatrix (flipCopy (R ∩ s)) (flipCopy (R ∩ s)) := by
  classical
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [rotateSites,Matrix.of_apply,diagonal_mul,submatrix_apply,flipCopy,
    Equiv.coe_fn_mk]
  by_cases h : a ∆ c = s
  · rw [select_xor,select_xor,symmDiff_comm c a,h]
  · rw [hX _ _ (by simpa only [select_diff] using h),
        hX _ _ (by simpa only [xor_both] using h),mul_zero,mul_zero]

theorem schmidt_permutation (X : Matrix J J ℂ) (e : J ≃ J) :
    schmidtSum (X.submatrix e e) = schmidtSum X := by
  have he : X.submatrix e e = (((X.submatrix id e)ᵀ).submatrix id e)ᵀ := rfl
  rw [he,schmidt_transpose,schmidt_columns,schmidt_transpose,schmidt_columns]

theorem norm_prescribed (R : Occ k) {s : Occ k}
    {X : Matrix (Occ k × J) (Occ k × J) ℂ} (hX : prescribed s X) :
    schmidtSum (rotateSites R X) = schmidtSum X := by
  have he : (diagonal (fun _ : Occ k × J => ∏ j ∈ R, legPhase s j))ᴴ *
      diagonal (fun _ => ∏ j ∈ R, legPhase s j) = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    funext _
    exact phase_isometry R s
  rw [rotate_prescribed R hX,schmidt_left_iso _ _ he,schmidt_permutation]

theorem quarter_mark_bound (R : Occ k) {s : Occ k}
    {X : Matrix (Occ k × J) (Occ k × J) ℂ} (hX : prescribed s X) :
    schmidtSum (rotateSites R X - X) ≤ 2 * schmidtSum X := by
  apply le_trans (schmidt_sub _ _)
  rw [norm_prescribed R hX,two_mul]

end Monitoring
