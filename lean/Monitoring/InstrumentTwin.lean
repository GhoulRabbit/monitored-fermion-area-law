import Monitoring.VectorRecord
import Monitoring.TwinAction

/-! Integrated trace norm contraction for two copies sharing one observation. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
open scoped Kronecker ComplexOrder
variable {D F Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
  {K : Ω → Matrix F D ℂ} {a : ℝ}

theorem entrywise.transpose (h : entrywise K) : entrywise (fun ω => (K ω)ᵀ) :=
  fun i j => h j i

variable [Fintype D] [Fintype F]

omit [MeasurableSpace Ω] in
theorem mass_transpose (K : Ω → Matrix F D ℂ) (H : Matrix D D ℂ) :
    mass (fun ω => (K ω)ᵀᴴ) H = mass K Hᵀ := by
  funext ω
  simp only [mass]
  rw [conjTranspose_conjTranspose,adj_transpose,← trace_transpose (K ω * Hᵀ * (K ω)ᴴ),
    transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem recordedBound.conjugate (h : recordedBound ξ K a) :
    recordedBound ξ (fun ω => (K ω)ᵀᴴ) a := by
  refine ⟨h.1.transpose.adjoint,?_⟩
  intro H hH
  rw [mass_transpose]
  simpa only [trace_transpose] using h.2 Hᵀ hH.transpose

variable [DecidableEq D] [DecidableEq F]

theorem recorded_same (h : recordedBound ξ K a) (M : Matrix D D ℂ) :
    Integrable (fun ω => schmidtSum (K ω * M * (K ω)ᵀ)) ξ ∧
    (∫ ω, schmidtSum (K ω * M * (K ω)ᵀ) ∂ξ) ≤ a * schmidtSum M := by
  simpa only [conjTranspose_conjTranspose] using recorded_pair h h.conjugate M

theorem instrument_twin {L : Ω → Operator D} (h : vectorBound ξ L a) (M : Operator D) :
    Integrable (fun ω => schmidtSum (applyTwin (L ω ⊗ₖ L ω) M)) ξ ∧
    (∫ ω, schmidtSum (applyTwin (L ω ⊗ₖ L ω) M) ∂ξ) ≤ a * schmidtSum M := by
  simp only [applyTwin_kron]
  exact recorded_same h.recorded M

end Monitoring
