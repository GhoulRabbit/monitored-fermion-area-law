import Monitoring.ClipCut
import Monitoring.FormParity
import Monitoring.ClipSplit

/-! Matrix of a chosen column across the cut. The right Majoranas carry the
parity of the left occupations and act by transposes on the column index. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
open scoped symmDiff
variable {k m n : ℕ} {S : Type*}

def slab (m n : ℕ) (U : Matrix (Occ (m+n)) S ℂ) (I : S) :
    Matrix (Occ m) (Occ n) ℂ := of fun a b => U (merge m n (a,b)) I

theorem single_row (U : Matrix (Occ k) S ℂ) (I : S) (u : Mode k) (a : Occ k) :
    (chainMajorana u * U) a I = amplitude u a * U (a ∆ {u.1}) I := by
  simp [Matrix.mul_apply,majorana_entry,ite_mul]

theorem left_slab (U : Matrix (Occ (m+n)) S ℂ) (I : S) (i : Fin m) (t : Bool) :
    slab m n (chainMajorana (Fin.castAdd n i,t) * U) I =
      chainMajorana (i,t) * slab m n U I := by
  ext a b
  rw [single_row]
  simp [slab,single_row,amp_left,toggle_left]

theorem right_slab (U : Matrix (Occ (m+n)) S ℂ) (I : S) (i : Fin n) (t : Bool) :
    slab m n (chainMajorana (Fin.natAdd m i,t) * U) I =
      occupationParity m * (slab m n U I * (chainMajorana (i,t))ᵀ) := by
  ext a b
  rw [occupationParity,diagonal_mul]
  simp only [slab,of_apply,single_row,amp_right,toggle_right]
  rw [Matrix.mul_apply]
  simp [transpose_apply,majorana_entry,mul_ite,mul_comm,mul_left_comm,mul_assoc]

def first (m n : ℕ) (u : Mode (m+n) → ℝ) : Mode m → ℝ :=
  fun i => u (Fin.castAdd n i.1,i.2)

def second (m n : ℕ) (u : Mode (m+n) → ℝ) : Mode n → ℝ :=
  fun i => u (Fin.natAdd m i.1,i.2)

theorem mode_sum {B : Type*} [AddCommMonoid B] (m n : ℕ) (g : Mode (m+n) → B) :
    ∑ i, g i = (∑ i : Mode m, g (Fin.castAdd n i.1,i.2)) +
      ∑ j : Mode n, g (Fin.natAdd m j.1,j.2) := by
  simp only [Mode,Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]

def realLin (v : Mode k → ℝ) := lin (fun i => (v i : ℂ))

theorem real_slab (U : Matrix (Occ (m+n)) S ℂ) (I : S) (v : Mode (m+n) → ℝ) :
    slab m n (realLin v * U) I =
      realLin (first m n v) * slab m n U I +
        occupationParity m * (slab m n U I * (realLin (second m n v))ᵀ) := by
  have e : slab m n (realLin v * U) I =
      ∑ i : Mode (m+n), (v i : ℂ) • slab m n (chainMajorana i * U) I := by
    ext a b
    simp only [slab,realLin,lin,Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
      Matrix.smul_apply,of_apply]
  rw [e,mode_sum m n]
  simp only [left_slab,right_slab,first,second,realLin,lin,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,transpose_sum,transpose_smul]

end Monitoring.Clip
