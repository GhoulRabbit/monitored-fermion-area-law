import Monitoring.SchmidtValue
import Mathlib.Tactic.Linarith

/-! Trace duality and the triangle inequality, including singular matrices. -/
noncomputable section
namespace Monitoring
open Matrix
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]

def leftContraction (V : Matrix D J ℂ) := (1 - V * Vᴴ).PosSemidef

theorem polar_witness (M : Matrix D J ℂ) :
    ∃ U : Matrix D J ℂ, leftContraction U ∧ leftRoot M * U = M ∧ M * Uᴴ = leftRoot M := by
  obtain ⟨R,hR,he,hf,hu⟩ := polar_data M
  let U := R * M
  have h : U * Uᴴ = leftRoot M * R := by
    unfold U
    rw [conjTranspose_mul,hR.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc R M,he]
  have h' : U * Uᴴ = R * leftRoot M := by
    unfold U
    rw [conjTranspose_mul,hR.1.eq,Matrix.mul_assoc,← Matrix.mul_assoc M,hf]
  have e : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
    calc
      _ = (R * leftRoot M) * (leftRoot M * R) := congrArg₂ (· * ·) h' h
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc R,leftRoot_sq,he,← h]
  refine ⟨U,?_,by rw [← Matrix.mul_assoc]; exact hu,?_⟩
  · have g := posSemidef_self_mul_conjTranspose (1 - U * Uᴴ)
    rw [conjTranspose_sub,conjTranspose_one,(posSemidef_self_mul_conjTranspose U).1.eq,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,e,sub_self,sub_zero] at g
    exact g
  · unfold U
    rw [conjTranspose_mul,hR.1.eq,← Matrix.mul_assoc,hf]

omit [DecidableEq D] in
theorem positive_trace_mul {X Y : Matrix D D ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨R,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hx
  have h := positive_trace (hy.mul_mul_conjTranspose_same R)
  rw [trace_mul_cycle R Y] at h
  exact (Complex.nonneg_iff.mp h).1

theorem schmidt_dual (M : Matrix D J ℂ) {V : Matrix D J ℂ} (hv : leftContraction V) :
    (M * Vᴴ).trace.re ≤ schmidtSum M := by
  obtain ⟨U,_,hu,he⟩ := polar_witness M
  have h := positive_trace_mul (leftRoot_psd M)
    ((posSemidef_self_mul_conjTranspose (U - V)).add hv)
  have e : (U - V) * (U - V)ᴴ + (1 - V * Vᴴ) =
      U * Uᴴ - U * Vᴴ - V * Uᴴ + 1 := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    abel
  have g : (leftRoot M * V * Uᴴ).trace = star (M * Vᴴ).trace := by
    have hx := congrArg Matrix.conjTranspose hu
    rw [conjTranspose_mul,(leftRoot_psd M).1.eq] at hx
    rw [trace_mul_cycle,hx,trace_mul_comm,← trace_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [e,Matrix.mul_add,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,he,trace_add,trace_sub,trace_sub,g] at h
  simp only [Complex.add_re,Complex.sub_re,Complex.star_def,Complex.conj_re] at h
  unfold schmidtSum
  linarith

theorem schmidt_add (M N : Matrix D J ℂ) :
    schmidtSum (M+N) ≤ schmidtSum M + schmidtSum N := by
  obtain ⟨U,h,_,he⟩ := polar_witness (M+N)
  have ha := add_le_add (schmidt_dual M h) (schmidt_dual N h)
  rw [← Complex.add_re,← trace_add,← Matrix.add_mul,he] at ha
  exact ha

theorem schmidt_neg (M : Matrix D J ℂ) : schmidtSum (-M) = schmidtSum M := by
  have h : leftRoot (-M) = leftRoot M := by
    symm
    apply (leftRoot_psd M).eq_sqrt_of_sq_eq (posSemidef_self_mul_conjTranspose _)
    rw [pow_two,leftRoot_sq,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  unfold schmidtSum
  rw [h]

theorem schmidt_sub (M N : Matrix D J ℂ) :
    schmidtSum (M-N) ≤ schmidtSum M + schmidtSum N := by
  simpa only [sub_eq_add_neg,schmidt_neg] using schmidt_add M (-N)

end Monitoring
