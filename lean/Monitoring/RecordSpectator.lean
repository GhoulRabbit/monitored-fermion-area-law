import Monitoring.VectorRecord

/-! Extension of a measurement to a finite spectator space. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory Finset
open scoped Kronecker
variable {D F Ω : Type*} {J : Type*} [Fintype D] [Fintype F] [Fintype J]

theorem space_columns (v : D × J → ℂ) :
    squareMass v = ∑ j, squareMass (fun i => v (i,j)) := by
  simp only [squareMass,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

variable [DecidableEq J]

theorem through_spectator (K : Matrix F D ℂ) (v : D × J → ℂ) :
    squareMass ((K ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ v) =
    ∑ j, squareMass (K *ᵥ fun i => v (i,j)) := by
  rw [space_columns]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply]

variable [MeasurableSpace Ω] {ξ : Measure Ω} {K : Ω → Matrix F D ℂ} {a : ℝ}

theorem vectorBound.spectator (h : vectorBound ξ K a) :
    vectorBound ξ (fun ω => K ω ⊗ₖ (1 : Matrix J J ℂ)) a := by
  constructor
  · rintro ⟨i,j⟩ ⟨l,m⟩
    simp only [kronecker_apply]
    exact (h.1 i l).mul measurable_const
  intro v
  simp only [through_spectator]
  rw [space_columns v]
  let f := fun (j : J) (ω : Ω) => squareMass (K ω *ᵥ fun i => v (i,j))
  have hfi : ∀ j ∈ univ, Integrable (f j) ξ := fun j _ => (h.2 _).1
  refine ⟨integrable_finset_sum _ hfi,?_⟩
  rw [integral_finset_sum _ hfi,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (h.2 _).2

end Monitoring
