import Monitoring.CovMain
import Monitoring.FormSolved

/-! Both directions of a real Majorana frame preserve the Majorana span. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

theorem real_modes (x : Mode k → ℝ) : realLin x ∈ modes k :=
  (modes k).sum_mem fun i _ => (modes k).smul_mem _ (mode_mem i)

theorem inverse_rotation (P : Oriented k) (i : Mode k) :
    rotate P (realLin (fun j => P.val.2 j i)) = chainMajorana i := by
  let v := fun j => P.val.2 j i
  have hh : rotate P (realLin v) = ∑ j, (v j : ℂ) • realLin (P.val.2 j) := by
    refine Eq.trans (b:=∑ j, (v j : ℂ) • rotate P (chainMajorana j)) ?_
      (sum_congr rfl fun j _ => congrArg ((v j : ℂ) • ·) (rotate_generator P j))
    simp only [rotate,realLin,lin,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.smul_mul,Matrix.mul_smul]
  rw [hh]
  simp only [v,realLin,lin,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← sum_smul,real_orth P.property.1.2,ite_smul,one_smul,zero_smul,
    sum_ite_eq,mem_univ,if_true]

theorem regular_frame (P : Oriented k) : regular (matrixOf P) := by
  have hu := unitOf P
  have hv := Matrix.mul_eq_one_comm.mp hu
  refine ⟨⟨⟨_,_,hu,hv⟩,rfl⟩,moves_of_generators (fun i =>
    ⟨_,real_modes (P.val.2 i),transport_column P i⟩),moves_of_generators ?_⟩
  intro i
  refine ⟨_,real_modes (fun j => P.val.2 j i),?_⟩
  rw [← inverse_rotation P i,rotate,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]

theorem regular_adjoint {M : Mat k} (h : regular M) : regular Mᴴ := by
  obtain ⟨⟨U,rfl⟩,h,g⟩ := h
  refine ⟨⟨⟨(↑U : Mat k)ᴴ,(↑(U⁻¹) : Mat k)ᴴ,?_,?_⟩,rfl⟩,g,?_⟩
  · rw [← conjTranspose_mul,Units.inv_mul,conjTranspose_one]
  · rw [← conjTranspose_mul,Units.mul_inv,conjTranspose_one]
  · rwa [conjTranspose_conjTranspose]

theorem regular_scalar {M : Mat k} (h : regular M) {s : ℂ} (hs : s ≠ 0) :
    regular (s • M) := by
  obtain ⟨⟨U,rfl⟩,h,g⟩ := h
  refine ⟨⟨⟨_,s⁻¹ • (↑(U⁻¹) : Mat k),?_,?_⟩,rfl⟩,moves_scale h _,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hs,one_smul,Units.mul_inv]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hs,one_smul,Units.inv_mul]
  · rw [conjTranspose_smul]
    exact moves_scale g _

end Monitoring.Pure
