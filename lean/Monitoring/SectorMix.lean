import Monitoring.SectorTwirl

/-! Orthogonality and preservation of degree in the change of word basis. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
variable {k : ℕ}

theorem rotate_adj (P : Oriented k) (A : Mat k) :
    (rotate P A)ᴴ = rotate P Aᴴ := by
  rw [rotate,rotate,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem rotate_pair (P : Oriented k) (A B : Mat k) :
    pair (rotate P A) (rotate P B) = pair A B := by
  rw [pair,pair,rotate_adj,← rotate_mul,rotate,trace_mul_cycle,
    Matrix.mul_eq_one_comm.mp (unitOf P),Matrix.one_mul]

def mixWords (P : Oriented k) : Matrix (Index k) (Index k) ℂ :=
  Matrix.of fun I => coeff (rotate P (word I))

theorem mixWords_unit (P : Oriented k) :
    mixWords P * (mixWords P)ᴴ = 1 := by
  ext I J
  simp only [mixWords,mul_apply,of_apply,conjTranspose_apply,one_apply]
  rw [parseval,rotate_pair,orthogonal]

theorem mixWords_degree (P : Oriented k) (I J : Index k) (hne : I.card ≠ J.card) :
    mixWords P I J = 0 := by
  have h := twirl_balanced (rotate P (word I)) (word J)
  have e : rotate P (eigen k I.card • word I) = eigen k I.card • rotate P (word I) := by
    rw [rotate,rotate,Matrix.mul_smul,Matrix.smul_mul]
  have hr : star (eigen k J.card) = eigen k J.card := by simp [eigen]
  rw [twirl_rotate,twirl_word,e,twirl_word,pair_left,pair_right,hr] at h
  by_contra hne'
  exact hne (eigen_injective k (mul_right_cancel₀ hne' h))

theorem rotate_expansion (P : Oriented k) (I : Index k) :
    rotate P (word I) = ∑ J, mixWords P I J • word J :=
  (word_expansion (rotate P (word I))).symm

end Monitoring.Sector
