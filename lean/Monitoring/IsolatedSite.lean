import Monitoring.RecordParity
import Monitoring.LocalOutcome

/-! Trace norm of an observed odd block, including arbitrary spectator sites. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
variable {D Ω : Type*} [DecidableEq D]

def readout (p : D → Bool) (u v : ℂ) :=
  diagonal (fun i => if p i then v else u)

variable [Fintype D]

theorem odd_readout (p : D → Bool) (u v : ℂ) (M : Matrix D D ℂ) :
    readout p u v * parityBlock p true M * (readout p u v)ᴴ =
    diagonal (fun i => if p i then v * star u else u * star v) * parityBlock p true M := by
  ext i j
  rw [readout,diagonal_conjTranspose,mul_diagonal,diagonal_mul,diagonal_mul]
  cases hi : p i <;> cases hj : p j <;> simp [parityBlock,hi,hj] <;> ring

theorem odd_readout_exact (p : D → Bool) (u v : ℂ) (M : Matrix D D ℂ) :
    schmidtSum (readout p u v * parityBlock p true M * (readout p u v)ᴴ) =
    ‖u*v‖ * schmidtSum (parityBlock p true M) := by
  rw [odd_readout]
  apply schmidt_diagonal_scale (norm_nonneg _)
  intro i
  split <;> simp [norm_mul,mul_comm]

theorem sector_readout (p : D → Bool) (u v : ℂ) (odd : Bool) (M : Matrix D D ℂ) :
    parityBlock p odd (readout p u v * M * (readout p u v)ᴴ) =
      readout p u v * parityBlock p odd M * (readout p u v)ᴴ := by
  ext i j
  simp only [parityBlock,readout,of_apply,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  split <;> simp

variable [MeasurableSpace Ω] {ξ : Measure Ω} {a : ℝ}

omit [Fintype D] in
theorem readout_entries (p : D → Bool) {u v : Ω → ℂ} (hu : Measurable u) (hv : Measurable v) :
    entrywise (fun ω => readout p (u ω) (v ω)) := by
  intro i j
  by_cases e : i = j
  · subst j
    cases h : p i
    · simpa [readout,h] using hu
    · simpa [readout,h] using hv
  · simp [readout,diagonal_apply_ne _ e]

theorem odd_price (p : D → Bool) {u v : Ω → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun ω => ‖u ω * v ω‖) ξ)
    (hb : (∫ ω, ‖u ω * v ω‖ ∂ξ) ≤ a) (M : Matrix D D ℂ) :
    recordPrice ξ (fun ω => readout p (u ω) (v ω) * parityBlock p true M *
      (readout p (u ω) (v ω))ᴴ) (a * schmidtSum M) := by
  have hk := readout_entries p hu hv
  refine ⟨(hk.product (constant_entries _)).product hk.adjoint,?_⟩
  simp only [odd_readout_exact]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const]
  exact mul_le_mul hb (parity_price p true M) (schmidt_nonneg _)
    ((integral_nonneg fun _ => norm_nonneg _).trans hb)

variable {k : ℕ} {J : Type*} [DecidableEq J]

theorem site_readout (i : Fin k) (u v : ℂ) :
    outcome J i u v = readout (fun s : Occ k × J => decide (i ∈ s.1)) u v := by
  simp [outcome,readout,response]

end Monitoring
