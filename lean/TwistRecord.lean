import TwistMass

/-! Recover the vacant input in the physical basis, with an arbitrary
spectator and possibly singular normal form. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame Clip
variable {k : ℕ} {J : Type*} {K : Mat k} {t : Clip.Data k} {s : ℝ}

def inBasis (U : Oriented k) (X : Matrix (Occ k) J ℂ) := (matrixOf U)ᴴ * X

def eraseModes (V : Oriented k) (r : List (Fin k)) : Mat k :=
  matrixOf V * wipe r * (matrixOf V)ᴴ

theorem inBasis_erase (V : Oriented k) (r : List (Fin k)) (X : Matrix (Occ k) J ℂ) :
    inBasis V (eraseModes V r * X) = wipe r * inBasis V X := by
  simp only [inBasis, eraseModes, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixOf V)ᴴ (matrixOf V),
      Matrix.mul_eq_one_comm.mp (unitOf V), Matrix.one_mul]

theorem inBasis_filter (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) :
    inBasis t.1 (K * X) = scaleRows s t.2.2 (inBasis t.2.1 X) := by
  ext a j
  exact congrFun (Clip.rows_normal hK X a) j

variable [Fintype J]

theorem empty_record (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) (r : List (Fin k)) (hr : r.Nodup) :
    vacant r.toFinset (inBasis t.1 (K * (eraseModes t.2.1 r * X))) ∧
    marked r.toFinset (inBasis t.1 (K * X)) ≤
      probabilityWeight (inBasis t.1 (K * (eraseModes t.2.1 r * X))) := by
  rw [inBasis_filter hK, inBasis_erase, inBasis_filter hK]
  exact ⟨scaled_vacant _ _ _ _, marked_le_erased _ _ _ hr _⟩

def eventMass (q : Occ k) (U : Oriented k) (Y : Matrix (Occ k) J ℂ) :=
  ∑ a : Occ k, if q ⊆ a then Clip.probabilities U (Clip.normalize Y) a else 0

theorem joint_le_marked (q : Occ k) (U : Oriented k) (Y : Matrix (Occ k) J ℂ) :
    probabilityWeight Y * eventMass q U Y ≤ marked q (inBasis U Y) := by
  by_cases hp : probabilityWeight Y = 0
  · rw [hp, zero_mul]
    exact marked_nn _ _
  apply le_of_eq
  rw [eventMass, marked, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [Clip.normalize, Clip.row_factor, scale_sq, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    rfl
  · rw [mul_zero]

theorem compare_record (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {r l : List (Fin k)} (hr : r.Nodup)
    (hl : l.Nodup) (hsub : r.toFinset ⊆ l.toFinset) (θ : ℝ) :
    let W := join (inBasis t.1 (K * X)) (inBasis t.1 (K * (eraseModes t.2.1 r * X)))
    probabilityWeight (K * X) * eventMass r.toFinset t.1 (K * X) *
      Real.sqrt (Real.cosh (4*θ))^r.toFinset.card ≤
        (Real.sqrt (probabilityWeight (boost θ l W)) +
          Real.sqrt (probabilityWeight (boost (-θ) l W))) / 2 := by
  obtain ⟨hV,hp⟩ := empty_record hK X r hr
  exact (mul_le_mul_of_nonneg_right (joint_le_marked _ _ _)
    (pow_nonneg (Real.sqrt_nonneg _) _)).trans (compare_boost hV hp θ hl hsub)

end Monitoring.Twist
