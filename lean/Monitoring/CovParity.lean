import Monitoring.CovBlock
import Monitoring.FormIsometry

/-! Fermion parity of the selected pure column and its reduction.
A frame may reverse orientation, so the column may have either sign. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


theorem parity_adj (k : ℕ) : (occupationParity k)ᴴ = occupationParity k := by
  simp [occupationParity,diagonal_conjTranspose]

theorem parity_lin (x : Mode k → ℂ) :
    occupationParity k * lin x = -(lin x * occupationParity k) := by
  simp only [lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    parity_cross,smul_neg,sum_neg_distrib]

theorem parity_frame (P : Oriented k) :
    ∃ c : ℂ, star c = c ∧ occupationParity k * matrixOf P = c • (matrixOf P * occupationParity k) := by
  let U := matrixOf P
  let H := Uᴴ * occupationParity k * U
  have hs : Hᴴ = H := by
    simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,parity_adj,Matrix.mul_assoc]
  have he (i : Mode k) : H * chainMajorana i = -(chainMajorana i * H) := by
    have tr := transport_column P i
    have e := congrArg Matrix.conjTranspose tr
    have sh : (realLin (P.val.2 i))ᴴ = realLin (P.val.2 i) := by simp [realLin,lin_star]
    rw [conjTranspose_mul,conjTranspose_mul,chain_star,sh] at e
    have hc : occupationParity k * realLin (P.val.2 i) =
        -(realLin (P.val.2 i) * occupationParity k) := parity_lin _
    change (matrixOf P)ᴴ * occupationParity k * matrixOf P * chainMajorana i =
      -(chainMajorana i * ((matrixOf P)ᴴ * occupationParity k * matrixOf P))
    rw [Matrix.mul_assoc,tr,← Matrix.mul_assoc,Matrix.mul_assoc _ (occupationParity k),
      hc,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,← e]
    simp only [Matrix.mul_assoc]
  have eq : H = H ∅ ∅ • occupationParity k := by
    have h := gram_of_creation hs (fun _ => -1) (by
      intro i
      rw [← creation_eq,creation,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_smul,Matrix.smul_mul,he,he,smul_neg,neg_sub_neg,neg_one_smul,← smul_neg,
        neg_sub])
    simpa [Frame.weight,occupationParity] using h
  have h0 : star (H ∅ ∅) = H ∅ ∅ :=
    congrArg (fun A : Mat k => A ∅ ∅) hs
  refine ⟨_,h0,?_⟩
  have h := congrArg (fun A : Mat k => U * A) eq
  change U * (Uᴴ * occupationParity k * U) = U * (H ∅ ∅ • occupationParity k) at h
  have eu : U * Uᴴ = 1 := unitOf P
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,eu,Matrix.one_mul,Matrix.mul_smul] at h

def state (m n : ℕ) (P : Oriented (m+n)) := slab m n (matrixOf P) ∅
def reduced (m n : ℕ) (P : Oriented (m+n)) := state m n P * (state m n P)ᴴ

theorem parity_reduced (m n : ℕ) (P : Oriented (m+n)) :
    occupationParity m * reduced m n P = reduced m n P * occupationParity m := by
  obtain ⟨c,hc,h⟩ := parity_frame P
  have e : occupationParity m * state m n P = c • (state m n P * occupationParity n) := by
    ext a b
    have g := congrArg (fun M : Mat (m+n) => M (merge m n (a,b)) ∅) h
    simp only [occupationParity,diagonal_mul,Matrix.smul_apply,mul_diagonal,merge_card,
      card_empty,pow_zero,mul_one,smul_eq_mul,pow_add] at g
    simp only [state,slab,occupationParity,diagonal_mul,Matrix.smul_apply,mul_diagonal,
      Matrix.of_apply,smul_eq_mul]
    rw [← mul_assoc,← g]
    have hb : (-1:ℂ)^b.card * (-1:ℂ)^b.card = 1 := by rw [← mul_pow]; simp
    linear_combination - (-1:ℂ)^a.card * matrixOf P (merge m n (a,b)) ∅ * hb
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,parity_adj,parity_adj,hc] at f
  rw [reduced,← Matrix.mul_assoc,e,Matrix.smul_mul,Matrix.mul_assoc,
    Matrix.mul_assoc (state m n P) (state m n P)ᴴ,f,Matrix.mul_smul]

end Monitoring.Covariance
