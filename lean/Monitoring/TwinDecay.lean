import Monitoring.OddDecay

/-! Odd-sector decay under a tensor square on the same record. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
open scoped Kronecker
variable {D Ω : Type*} [DecidableEq D] [Fintype D]

theorem schmidt_complex (z : ℂ) (M : Matrix D D ℂ) :
    schmidtSum (z • M) = ‖z‖ * schmidtSum M := by
  have h : diagonal (fun _ : D => z) * M = z • M := by ext; simp
  rw [← h]
  exact schmidt_diagonal_scale (norm_nonneg _) (fun _ => rfl) M

theorem twin_readout (p : D → Bool) (u v : ℂ) (M : Matrix D D ℂ) :
    applyTwin (readout p u v ⊗ₖ readout p u v) (parityBlock p true M) =
      (u * v) • parityBlock p true M := by
  rw [applyTwin_kron,readout,diagonal_transpose]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  cases hi : p i <;> cases hj : p j <;> simp [parityBlock,hi,hj] <;> ring

variable [MeasurableSpace Ω] {ξ : Measure Ω} {γ τ φ μ : ℝ} {E : Set Ω} {u v : Ω → ℂ}

theorem twin_odd_price (p : D → Bool) (hu : Measurable u) (hv : Measurable v)
    (hE : MeasurableSet E) (hμ : ξ.real E = Real.exp (-μ*τ))
    (hn : ∀ ω ∈ E, ∃ y θ ψ : ℝ, u ω = localAmplitude γ τ φ y θ (-1) ∧
      v ω = localAmplitude γ τ φ y ψ 1)
    (hr : ∀ ω ∉ E, u ω * v ω = 0) (M : Matrix D D ℂ) :
    recordPrice ξ (fun ω => applyTwin (readout p (u ω) (v ω) ⊗ₖ readout p (u ω) (v ω))
      (parityBlock p true M)) (Real.exp (-(μ + γ * Real.cos φ ^ 2 / 2) * τ) * schmidtSum M) := by
  obtain ⟨hi,h⟩ := odd_integral hE hμ hn hr
  simp only [twin_readout]
  constructor
  · intro i j
    simp only [smul_apply,smul_eq_mul]
    exact (hu.mul hv).mul measurable_const
  simp only [schmidt_complex]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,h]
  exact mul_le_mul_of_nonneg_left (parity_price p true M) (Real.exp_pos _).le

end Monitoring
