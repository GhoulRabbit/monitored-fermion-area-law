import Monitoring.CovComplex

/-! Compression to the chosen cut, in physical Majorana coordinates. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

def projection (P : Oriented k) :=
  (2:ℂ)⁻¹ • ((1 : Matrix (Mode k) (Mode k) ℂ) + Complex.I • complexSkew P)

theorem hermitian (P : Oriented k) : (projection P).IsHermitian := by
  rw [Matrix.IsHermitian,projection,conjTranspose_smul,conjTranspose_add,conjTranspose_one,
    conjTranspose_smul,complex_adj,Complex.star_def,Complex.conj_I,neg_smul_neg]
  simp [show (2:ℂ) = 1+1 by norm_num]

theorem projection_square (P : Oriented k) : projection P * projection P = projection P := by
  simp only [projection,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,complex_square,smul_smul,← sq (Complex.I),Complex.I_sq,
    neg_smul_neg,one_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

def left (m n : ℕ) : Mode m ↪ Mode (m+n) where
  toFun u := (Fin.castAdd n u.1,u.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h

def right (m n : ℕ) : Mode n ↪ Mode (m+n) where
  toFun u := (Fin.natAdd m u.1,u.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h

def join (m n : ℕ) : Mode m ⊕ Mode n → Mode (m+n) :=
  Sum.elim (left m n) (right m n)

theorem ranges (a : Mode m) (b : Mode n) : left m n a ≠ right m n b := by
  intro h
  have he : a.1.val = m + b.1.val := congrArg (fun i : Mode (m+n) => i.1.val) h
  omega

def part (m n : ℕ) (P : Oriented (m+n)) :=
  (projection P).submatrix (left m n) (left m n)

def rest (m n : ℕ) (P : Oriented (m+n)) :=
  (projection P).submatrix (right m n) (right m n)

theorem part_herm (m n : ℕ) (P : Oriented (m+n)) : (part m n P).IsHermitian :=
  (hermitian P).submatrix _

def across (m n : ℕ) (Y : Matrix (Occ (m+n)) E ℂ) (a : Mode m) (b : Mode n) :=
  corr Y (left m n a) (right m n b)

theorem crossing (P : Oriented (m+n)) (a : Mode m) (b : Mode n) :
    projection P (left m n a) (right m n b) =
      crossBlock (across m n (reference P)) a b := by
  simp [projection,one_apply,ranges,complexSkew,skew,across,crossBlock]
  ring

theorem whole (m n : ℕ) (P : Oriented (m+n)) :
    full (part m n P) (across m n (reference P)) (rest m n P) =
      (projection P).submatrix (join m n) (join m n) := by
  ext (i | i) (j | j)
  · rfl
  · exact (crossing P i j).symm
  · change star (crossBlock (across m n (reference P)) j i) = _
    rw [← crossing]
    exact congrArg (fun A : Matrix (Mode (m+n)) (Mode (m+n)) ℂ =>
      A (right m n i) (left m n j)) (hermitian P).eq
  · rfl

theorem pure (m n : ℕ) (P : Oriented (m+n)) :
    full (part m n P) (across m n (reference P)) (rest m n P) *
        full (part m n P) (across m n (reference P)) (rest m n P) =
      full (part m n P) (across m n (reference P)) (rest m n P) := by
  rw [whole]
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  have h := congrArg (fun A : Matrix (Mode (m+n)) (Mode (m+n)) ℂ =>
    A (join m n a) (join m n b)) (projection_square P)
  dsimp only at h
  rw [Matrix.mul_apply,mode_sum m n] at h
  exact h

end Monitoring.Covariance
