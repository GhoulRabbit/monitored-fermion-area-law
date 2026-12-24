import Monitoring.SectorWord

/-! Orthogonality of the labelled words under the normalized trace. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame
variable {k : ℕ}

def pair (A B : Mat k) : ℂ := (A * Bᴴ).trace / (Fintype.card (Occ k) : ℂ)
def turn (a : Mode k) (A : Mat k) := chainMajorana a * A * chainMajorana a

theorem pair_left (A B : Mat k) (z : ℂ) : pair (z • A) B = z * pair A B := by
  rw [pair,pair,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem pair_right (A B : Mat k) (z : ℂ) : pair A (z • B) = star z * pair A B := by
  rw [pair,pair,conjTranspose_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem pair_sum_left {α : Type*} (s : Finset α) (f : α → Mat k) (B : Mat k) :
    pair (∑ i ∈ s, f i) B = ∑ i ∈ s, pair (f i) B := by
  simp only [pair,Matrix.sum_mul,trace_sum,sum_div]

theorem pair_sum_right {α : Type*} (s : Finset α) (f : α → Mat k) (A : Mat k) :
    pair A (∑ i ∈ s, f i) = ∑ i ∈ s, pair A (f i) := by
  simp only [pair,conjTranspose_sum,Matrix.mul_sum,trace_sum,sum_div]

theorem turn_balanced (a : Mode k) (A B : Mat k) :
    pair (turn a A) B = pair A (turn a B) := by
  simp only [pair,turn,conjTranspose_mul,chain_star,Matrix.mul_assoc]
  rw [trace_mul_comm (chainMajorana a)]
  simp only [Matrix.mul_assoc]

theorem turn_word (a : Mode k) (I : Index k) :
    turn a (word I) = signature I a • word I := by
  rw [turn,word_signed I,smul_mul_assoc,Matrix.mul_assoc,cliff_square chain_relations,
    Matrix.mul_one]

theorem signature_real (a : Mode k) (I : Index k) :
    star (signature I a) = signature I a := by
  unfold signature
  split <;> simp

theorem orthogonal (I J : Index k) :
    pair (word I) (word J) = if I = J then 1 else 0 := by
  split
  next e =>
    subst J
    rw [pair,word_unit,trace_one,div_self]
    exact_mod_cast Fintype.card_ne_zero
  next e =>
    by_contra h
    apply e
    apply signature_injective k
    funext a
    have h1 := turn_balanced a (word I) (word J)
    rw [turn_word,turn_word,pair_left,pair_right,signature_real] at h1
    exact mul_right_cancel₀ h h1

end Monitoring.Sector
