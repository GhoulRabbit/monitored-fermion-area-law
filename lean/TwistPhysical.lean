import TwistFrame

/-! The probability on either side of the boost can be evaluated in the
physical basis. No regularity, nonzero-mass, or nondegeneracy assumption. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame Clip
open scoped Kronecker
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem join_basis (U : Oriented k) (X Y : Matrix (Occ k) J ℂ) :
    join (inBasis U X) (inBasis U Y) =
      applyTwin (onFirst J (matrixOf U)ᴴ ⊗ₖ onFirst J (matrixOf U)ᴴ) (join X Y) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [applyTwin, pairVec, mulVec, dotProduct, onFirst, Fintype.sum_prod_type,
    kronecker_apply, one_apply, join, inBasis, Matrix.mul_apply, mul_ite, ite_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem twin_weight {D : Type*} [Fintype D] [DecidableEq D] (A X : Operator D)
    (hA : Aᴴ * A = 1) :
    probabilityWeight (applyTwin (A ⊗ₖ A) X) = probabilityWeight X := by
  have ht : Aᵀ * (Aᵀ)ᴴ = 1 := by
    rw [show (Aᵀ)ᴴ = (Aᴴ)ᵀ by rfl, ← transpose_mul, hA, transpose_one]
  rw [applyTwin_kron, probabilityWeight, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (A * X), ht, Matrix.mul_one, conjTranspose_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, hA, Matrix.one_mul,
    probabilityWeight]

theorem physical_weight (U : Oriented k) (X Y : Matrix (Occ k) J ℂ) (θ : ℝ)
    {l : List (Fin k)} (hl : l.Nodup) (hu : l.toFinset = univ) :
    probabilityWeight (boost θ l (join (inBasis U X) (inBasis U Y))) =
      probabilityWeight (boost θ l (join X Y)) := by
  let A := onFirst J (matrixOf U)ᴴ
  have ha : Aᴴ * A = 1 := by
    rw [show A = (matrixOf U)ᴴ ⊗ₖ (1 : Operator J) by rfl,
      adj_tensor, conjTranspose_conjTranspose, conjTranspose_one,
      ← mul_kronecker_mul, unitOf, Matrix.one_mul, one_kronecker_one]
  have hc : Commute (A ⊗ₖ A) (regionG J univ) :=
    lifted_conserved J (conserved_adjoint (basis_conserved U))
  have he := ((hc.smul_right (θ : ℂ)).exp_right ℂ).eq
  rw [join_basis, ← flow_real _ _ hl, ← flow_real _ _ hl, hu,
    ← applyTwin_mul, ← he, applyTwin_mul, twin_weight _ _ ha]


theorem physical_comparison {K : Mat k} {t : Clip.Data k} {s : ℝ}
    (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {r l : List (Fin k)} (hr : r.Nodup)
    (hl : l.Nodup) (hu : l.toFinset = univ) (θ : ℝ) :
    let W := join (K * X) (K * (eraseModes t.2.1 r * X))
    probabilityWeight (K * X) * eventMass r.toFinset t.1 (K * X) *
      Real.sqrt (Real.cosh (4*θ))^r.toFinset.card ≤
        (Real.sqrt (probabilityWeight (boost θ l W)) +
          Real.sqrt (probabilityWeight (boost (-θ) l W))) / 2 := by
  have hh := compare_record hK X hr hl (by rw [hu]; exact subset_univ _) θ
  dsimp only at hh
  rw [physical_weight _ _ _ _ hl hu, physical_weight _ _ _ _ hl hu] at hh
  exact hh

theorem physical_schmidt {K : Mat k} {t : Clip.Data k} {s : ℝ}
    (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {r l : List (Fin k)} (hr : r.Nodup)
    (hl : l.Nodup) (hu : l.toFinset = univ) (θ : ℝ) :
    let W := join (K * X) (K * (eraseModes t.2.1 r * X))
    probabilityWeight (K * X) * eventMass r.toFinset t.1 (K * X) *
      Real.sqrt (Real.cosh (4*θ))^r.toFinset.card ≤
        (schmidtSum (boost θ l W) + schmidtSum (boost (-θ) l W)) / 2 := by
  exact (physical_comparison hK X hr hl hu θ).trans
    (div_le_div_of_nonneg_right (add_le_add (sqrt_le_schmidt _) (sqrt_le_schmidt _))
      (by norm_num))

end Monitoring.Twist
