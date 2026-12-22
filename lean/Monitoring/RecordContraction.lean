import Monitoring.SchmidtTriangle

/-! The trace norm of a recorded map from a positive quadratic estimate. -/
noncomputable section
namespace Monitoring
open Matrix
open scoped ComplexOrder
variable {D J F : Type*} [Fintype D] [Fintype J] [Fintype F]

theorem recorded_cross {H : Matrix D D ℂ} (hH : H.PosSemidef) (A B : Matrix F D ℂ) :
    2 * (A * H * Bᴴ).trace.re ≤ (A * H * Aᴴ).trace.re + (B * H * Bᴴ).trace.re := by
  have hp := (Complex.nonneg_iff.mp (positive_trace
    (hH.mul_mul_conjTranspose_same (A-B)))).1
  have e : (B * H * Aᴴ).trace = star (A * H * Bᴴ).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hH.1.eq,Matrix.mul_assoc]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,e] at hp
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re] at hp
  linarith

variable [DecidableEq D] [DecidableEq J]

theorem leftContraction.adjoint {U : Matrix D J ℂ} (hU : leftContraction U) :
    leftContraction Uᴴ := by
  unfold leftContraction at *
  let P := 1 - Uᴴ * U
  have e : Pᴴ = P := by
    simp [P,conjTranspose_sub,conjTranspose_mul]
  have hp := (posSemidef_self_mul_conjTranspose P).add
    (hU.conjTranspose_mul_mul_same U)
  rw [e] at hp
  rw [conjTranspose_conjTranspose]
  convert hp using 1
  unfold P
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  abel

theorem trace_contract {U : Matrix D J ℂ} (hU : leftContraction U)
    {H : Matrix J J ℂ} (hH : H.PosSemidef) :
    (U * H * Uᴴ).trace.re ≤ H.trace.re := by
  have h := hU.adjoint
  rw [leftContraction,conjTranspose_conjTranspose] at h
  have g := positive_trace_mul hH h
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at g
  rw [trace_mul_cycle,trace_mul_comm]
  exact sub_nonneg.mp g

variable [DecidableEq F]

omit [DecidableEq J] in
theorem instrument_majorant (M : Matrix D J ℂ) :
    ∃ H : Matrix D D ℂ, ∃ P : Matrix J J ℂ, H.PosSemidef ∧ P.PosSemidef ∧
      H.trace.re = schmidtSum M ∧ P.trace.re = schmidtSum M ∧
      ∀ (A : Matrix F D ℂ) (B : Matrix F J ℂ),
        2 * schmidtSum (A * M * Bᴴ) ≤ (A * H * Aᴴ).trace.re + (B * P * Bᴴ).trace.re := by
  obtain ⟨V,_,hv,he⟩ := polar_witness M
  let H := leftRoot M
  have hp := leftRoot_psd M
  let P := Vᴴ * H * V
  have hP : P.PosSemidef := hp.conjTranspose_mul_mul_same V
  have et : P.trace = H.trace := by
    unfold P H
    rw [trace_mul_cycle,trace_mul_comm,← Matrix.mul_assoc (leftRoot M),hv,he]
  refine ⟨H,P,hp,hP,rfl,congrArg Complex.re et,?_⟩
  intro A B
  obtain ⟨U,hu,_,hr⟩ := polar_witness (A * M * Bᴴ)
  have h := recorded_cross hp A (U*B*Vᴴ)
  have e : A * leftRoot M * (U * B * Vᴴ)ᴴ = A * M * Bᴴ * Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc (leftRoot M),hv]
    simp only [Matrix.mul_assoc]
  have f : U * B * Vᴴ * leftRoot M * (U * B * Vᴴ)ᴴ = U * (B * P * Bᴴ) * Uᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,P,H,Matrix.mul_assoc]
  rw [e,hr,f] at h
  exact h.trans (add_le_add le_rfl (trace_contract hu (hP.mul_mul_conjTranspose_same B)))

end Monitoring
