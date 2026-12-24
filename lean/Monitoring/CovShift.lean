import Monitoring.CovBlock
import Monitoring.FormSolved

/-! The shifted cut compression is positive definite. Its transpose
is its reflection about the identity. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Module
open scoped ComplexOrder
variable {k m n : ℕ}

structure Paired (H : Coeff k) : Prop where
  herm : Hᴴ = H
  reflection : Hᵀ = (2:ℂ) • (1 : Coeff k) - H
  lower : ∀ x : CVec k, 0 ≤ star x ⬝ᵥ ((H - (1/2:ℂ) • (1 : Coeff k)) *ᵥ x)

theorem skew_flip (P : Oriented k) : (complexSkew P)ᵀ = -complexSkew P := by
  ext a b
  have h := congrArg (fun A : Matrix (Mode k) (Mode k) ℝ => A a b) (skew_adj P)
  simp only [conjTranspose_apply,star_trivial,neg_apply] at h
  simp [complexSkew,h]

theorem mirror (P : Oriented k) : (projection P)ᵀ = 1 - projection P := by
  rw [projection,transpose_smul,transpose_add,transpose_one,transpose_smul,skew_flip]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,neg_apply]
  ring

theorem part_flip (m n : ℕ) (P : Oriented (m+n)) : (part m n P)ᵀ = 1 - part m n P := by
  rw [part,transpose_submatrix,mirror]
  ext a b
  simp [one_apply]

def shift (C : Coeff k) := C + (1/2:ℂ) • (1 : Coeff k)

theorem shift_paired (m n : ℕ) (P : Oriented (m+n)) : Paired (shift (part m n P)) := by
  constructor
  · rw [shift,conjTranspose_add,(part_herm m n P).eq,conjTranspose_smul,conjTranspose_one]
    simp [show (2:ℂ) = 1+1 by norm_num]
  · rw [shift,transpose_add,part_flip,transpose_smul,transpose_one]
    ext a b
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · intro x
    rw [shift,add_sub_cancel_right]
    have h := posSemidef_self_mul_conjTranspose (projection P)
    rw [(hermitian P).eq,projection_square] at h
    exact (h.submatrix (left m n)).2 x

theorem Paired.pos {H : Coeff k} (h : Paired H) {x : CVec k} (hn : x ≠ 0) :
    0 < star x ⬝ᵥ (H *ᵥ x) := by
  have lo := h.lower x
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] at lo
  refine lt_of_lt_of_le (mul_pos ?_ (dotProduct_star_self_pos_iff.mpr hn)) lo
  exact div_pos zero_lt_one two_pos

theorem Paired.real {H : Coeff k} (h : Paired H) {x : CVec k} (hn : x ≠ 0)
    {c : ℂ} (e : H *ᵥ x = c • x) : ∃ a : ℝ, 0 < a ∧ c = (a : ℂ) := by
  have hp := h.pos hn
  rw [e,dotProduct_smul,smul_eq_mul] at hp
  have hq := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hn)
  have hr := Complex.pos_iff.mp hp
  rw [Complex.mul_re,Complex.mul_im,← hq.2,mul_zero,sub_zero,mul_zero,zero_add] at hr
  have hc := (mul_pos_iff_of_pos_right hq.1).mp hr.1
  refine ⟨c.re,hc,?_⟩
  exact Complex.ext rfl ((mul_eq_zero.mp hr.2.symm).resolve_right hq.1.ne')

theorem Paired.star_eigen {H : Coeff k} (h : Paired H)
    {x : CVec k} {a : ℝ} (e : H *ᵥ x = (a : ℂ) • x) :
    H *ᵥ star x = ((2-a : ℝ) : ℂ) • star x := by
  have g := congrArg star e
  rw [star_mulVec,h.herm,← mulVec_transpose,h.reflection,sub_mulVec,
    smul_mulVec_assoc,one_mulVec,star_smul,Complex.star_def,Complex.conj_ofReal] at g
  rw [Complex.ofReal_sub,Complex.ofReal_ofNat,sub_smul]
  rw [← g]
  abel

theorem Paired.reflect_pair {H : Coeff k} (h : Paired H)
    (x z : CVec k) :
    (H *ᵥ x) ⬝ᵥ z = (2:ℂ) * (x ⬝ᵥ z) - x ⬝ᵥ (H *ᵥ z) := by
  rw [← vecMul_transpose H x,← dotProduct_mulVec,h.reflection,
    sub_mulVec,smul_mulVec_assoc,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem Paired.isotropic {H : Coeff k} (h : Paired H)
    {x : CVec k} {a : ℝ} (ha : a < 1) (e : H *ᵥ x = (a : ℂ) • x) :
    x ⬝ᵥ x = 0 := by
  have q := h.reflect_pair x x
  rw [e,smul_dotProduct,dotProduct_smul,smul_eq_mul] at q
  have ne : (a : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne)
  exact (mul_eq_zero.mp (show ((a:ℂ)-1)*(x ⬝ᵥ x) = 0 by linear_combination q/2)).resolve_left ne

end Monitoring.Covariance
