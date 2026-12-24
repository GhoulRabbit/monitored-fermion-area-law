import Monitoring.CovError

/-! The vacuum covariance defines an orthogonal complex structure.
The identity persists under every allowed frame. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

def baseSkew (k : ℕ) := Matrix.of (corr (emptyState k))

theorem base_adj (k : ℕ) : (baseSkew k)ᴴ = - baseSkew k := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [conjTranspose_apply,star_trivial,neg_apply,baseSkew,of_apply,vacuum_cov]
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [partner,direct]
  · simp [partner,h,Ne.symm h]

theorem base_square (k : ℕ) : baseSkew k * baseSkew k = -1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [baseSkew,mul_apply,Matrix.of_apply,vacuum_cov,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,Matrix.neg_apply,one_apply]
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [partner,direct]
  · simp [partner,h,Ne.symm h]

def skew (P : Oriented k) := Matrix.of (corr (reference P))

theorem change_basis (P : Oriented k) :
    skew P = (R P)ᴴ * baseSkew k * R P := by
  have e := transform P (reference P)
  have h : (R P)ᴴ * R P = 1 := Matrix.mul_eq_one_comm.mp P.property.1.2
  rw [reference_frame] at e
  rw [baseSkew,e,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_one]
  rfl

theorem skew_adj (P : Oriented k) : (skew P)ᴴ = - skew P := by
  rw [change_basis,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    base_adj,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem skew_square (P : Oriented k) : skew P * skew P = -1 := by
  have h : R P * (R P)ᴴ = 1 := P.property.1.2
  rw [change_basis]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R P) (R P)ᴴ,h,Matrix.one_mul,← Matrix.mul_assoc (baseSkew k),
    base_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_eq_one_comm.mp h]

def complexSkew (P : Oriented k) := Matrix.of fun i j => (skew P i j : ℂ)

theorem complex_adj (P : Oriented k) : (complexSkew P)ᴴ = - complexSkew P := by
  ext i j
  have h := congrArg (fun A : Matrix (Mode k) (Mode k) ℝ => A i j) (skew_adj P)
  simp only [conjTranspose_apply,star_trivial,neg_apply] at h
  simp [complexSkew,h]

theorem complex_square (P : Oriented k) : complexSkew P * complexSkew P = -1 := by
  ext i j
  have h := congrArg (fun A : Matrix (Mode k) (Mode k) ℝ => A i j) (skew_square P)
  simp only [mul_apply,neg_apply,one_apply] at h
  simp only [complexSkew,mul_apply,of_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,
    h,neg_apply,one_apply,Complex.ofReal_neg,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]

end Monitoring.Covariance
