import Monitoring.FormCreation

/-! The empty occupation realizes the top singular value for contractive weights. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

theorem scale_gram (A : Mat k) :
    scale (rowsOf (Aᴴ * A)) = scale (rowsOf A) * scale (rowsOf A) := by
  change ‖(toEuclideanLin (Aᴴ * A)).toContinuousLinearMap‖ =
    ‖(toEuclideanLin A).toContinuousLinearMap‖ * ‖(toEuclideanLin A).toContinuousLinearMap‖
  rw [toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Occ k) ℂ).toBasis), toLin_conjTranspose]
  exact ContinuousLinearMap.norm_adjoint_comp_self _

theorem scale_right {V : Mat k} (hv : V * Vᴴ = 1) (A : Mat k) :
    scale (rowsOf (A * V)) = scale (rowsOf A) := by
  have e (M N : Mat k) : hilbert (rowsOf (M * N)) = hilbert (rowsOf M) * hilbert (rowsOf N) := by
    change (toEuclideanLin (M * N)).toContinuousLinearMap =
      (toEuclideanLin M).toContinuousLinearMap * (toEuclideanLin N).toContinuousLinearMap
    rw [toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Occ k) ℂ).toBasis)]
    rfl
  have f : hilbert (rowsOf Vᴴ) = star (hilbert (rowsOf V)) := by
    change (toEuclideanLin Vᴴ).toContinuousLinearMap =
      star (toEuclideanLin V).toContinuousLinearMap
    rw [toEuclideanLin_eq_toLin_orthonormal,toLin_conjTranspose]
    rfl
  have o : hilbert (rowsOf (1 : Mat k)) = 1 := by
    change (toEuclideanLin (1 : Mat k)).toContinuousLinearMap = 1
    rw [toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]
    rfl
  have u : hilbert (rowsOf V) ∈ unitary _ := by
    constructor
    · rw [← f,← e,Matrix.mul_eq_one_comm.mp hv,o]
    · rw [← f,← e,hv,o]
  unfold scale
  rw [e,CStarRing.norm_mul_mem_unitary _ u]

theorem scale_weight {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    scale (rowsOf (weight z)) = 1 := by
  let L := (toEuclideanLin (weight z)).toContinuousLinearMap
  change ‖L‖ = 1
  have e (x : EuclideanSpace ℂ (Occ k)) (a : Occ k) :
      L x a = (∏ i ∈ a, z i) * x a := by
    change (diagonal (fun b : Occ k => ∏ i ∈ b, z i) *ᵥ (fun j => x j)) a = _
    rw [Matrix.mulVec_diagonal]
  apply le_antisymm
  · apply L.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro a _
    rw [e,norm_mul,norm_prod]
    have h : ∏ i ∈ a, ‖z i‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hz i)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h) _
  let v : EuclideanSpace ℂ (Occ k) := EuclideanSpace.single ∅ 1
  have vv : ‖v‖ = 1 := by simp [v]
  have ve : L v = v := by
    ext a
    rw [e]
    by_cases h : a = ∅ <;> simp [v,h,EuclideanSpace.single_apply]
  simpa only [ve,vv,mul_one] using L.le_opNorm v

end Monitoring.Frame
