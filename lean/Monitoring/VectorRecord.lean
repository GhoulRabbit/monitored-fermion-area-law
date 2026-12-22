import Monitoring.InstrumentBound

/-! Passing from vector bounds for an instrument to recorded trace bounds. -/
noncomputable section
namespace Monitoring
open Matrix Finset MeasureTheory
variable {D F J Ω : Type*} [Fintype D] [Fintype F] [Fintype J] [MeasurableSpace Ω]
  {ξ : Measure Ω} {K : Ω → Matrix F D ℂ} {a : ℝ}

def squareMass (v : D → ℂ) := ∑ i, Complex.normSq (v i)

def vectorBound (ξ : Measure Ω) (K : Ω → Matrix F D ℂ) (a : ℝ) : Prop :=
  entrywise K ∧ ∀ v : D → ℂ, Integrable (fun ω => squareMass (K ω *ᵥ v)) ξ ∧
    (∫ ω, squareMass (K ω *ᵥ v) ∂ξ) ≤ a * squareMass v

theorem mass_columns (R : Matrix D J ℂ) :
    (R * Rᴴ).trace.re = ∑ j, squareMass (fun i => R i j) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,squareMass]
  rw [Finset.sum_comm]

theorem measured_columns (A : Matrix F D ℂ) (R : Matrix D J ℂ) :
    (A * (R * Rᴴ) * Aᴴ).trace.re = ∑ j, squareMass (A *ᵥ fun i => R i j) := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (A * R),← conjTranspose_mul,mass_columns]
  rfl

theorem vectorBound.recorded (h : vectorBound ξ K a) : recordedBound ξ K a := by
  refine ⟨h.1,?_⟩
  intro H hH
  obtain ⟨U,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hH
  let R := Uᴴ
  have he : Uᴴ * U = R * Rᴴ := by simp [R]
  rw [he,mass_columns]
  let f := fun (j : D) (ω : Ω) => squareMass (K ω *ᵥ fun i => R i j)
  have hfi : ∀ j ∈ univ, Integrable (f j) ξ := fun j _ => (h.2 _).1
  have hf : mass K (R * Rᴴ) = fun ω => ∑ j, f j ω := by
    funext ω
    exact measured_columns (K ω) R
  rw [hf]
  refine ⟨integrable_finset_sum _ hfi,?_⟩
  rw [integral_finset_sum _ hfi,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (h.2 _).2

end Monitoring
