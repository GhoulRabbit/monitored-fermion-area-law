import Monitoring.ClipColumns
import Monitoring.ClipEntropy

/-! From any purification of the normalized output to the occupation
probabilities in its Majorana frame. The vacuum and the output are
reshaped in the same order of sites. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
open scoped ComplexOrder
variable {m n k : ℕ} {E : Type*} [Fintype E] {b : ℝ}

def block (m n : ℕ) (X : Matrix (Occ (m+n)) E ℂ) : Matrix (Occ m) (Occ n × E) ℂ :=
  Matrix.of fun a j => X (merge m n (a,j.1)) j.2

def auxRows (P : Oriented k) (X : Matrix (Occ k) E ℂ) (I : Occ k) :=
  fun j => ((matrixOf P)ᴴ * X) I j

def probabilities (P : Oriented k) (X : Matrix (Occ k) E ℂ) (I : Occ k) :=
  weight (auxRows P X I)

omit [Fintype E] in
theorem block_eq (P : Oriented (m+n)) (X : Matrix (Occ (m+n)) E ℂ) :
    block m n X = ∑ I, extend (slab m n (matrixOf P) I) (auxRows P X I) := by
  ext a z
  have h : matrixOf P * ((matrixOf P)ᴴ * X) = X := by
    rw [← Matrix.mul_assoc,unitOf,Matrix.one_mul]
  have e := congrArg (fun A : Matrix (Occ (m+n)) E ℂ => A (merge m n (a,z.1)) z.2) h
  rw [Matrix.sum_apply]
  exact e.symm.trans Matrix.mul_apply

theorem probabilities_diag (P : Oriented k) (X : Matrix (Occ k) E ℂ) (I : Occ k) :
    ((matrixOf P)ᴴ * (X * Xᴴ) * matrixOf P) I I = (probabilities P X I : ℂ) := by
  have e : (matrixOf P)ᴴ * (X * Xᴴ) * matrixOf P =
      ((matrixOf P)ᴴ * X) * ((matrixOf P)ᴴ * X)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e,mul_apply,probabilities,weight,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [auxRows,conjTranspose_apply,Complex.ofReal_pow,mul_comm]
  exact Complex.conj_mul' _

theorem output_cost (hb : 0 < b) (hu : b ≤ 1/2)
    (P : Oriented (m+n)) (X : Matrix (Occ (m+n)) E ℂ)
    (hn : ∑ i, values (block m n X) i = 1) :
    0 < loss b (probabilities P X) ∧
      spectralRenyi b (values (block m n X)) ≤
        spectralRenyi b (values (slab m n (matrixOf P) ∅)) +
          Real.log (loss b (probabilities P X)) / (1-b) := by
  choose s len eq using column_steps m n P
  have he : block m n X = purify (slab m n (matrixOf P) ∅) s (auxRows P X) := by
    rw [block_eq P X]
    exact sum_congr rfl fun I _ => congrArg (fun W => extend W (auxRows P X I)) (eq I)
  rw [he] at hn ⊢
  exact sum_cost hb hu _ _ _ len hn

end Monitoring.Clip
