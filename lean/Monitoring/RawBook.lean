import Monitoring.History
import Monitoring.ComponentCost
import Monitoring.SchmidtHom
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Local exploration weights and the trace norms of the corresponding
unnormalized matrices. Neither independence nor positivity of a component
matrix is required. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset MeasureTheory

variable {Ω D C F : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    [Fintype F] {ξ : Measure Ω} {z q R M : ℝ}

structure Family (C F D : Type*) [Fintype F] [Fintype D] [DecidableEq D]
    (ξ : Measure Ω) (z q R : ℝ) where
  terms : Finset C
  code : C → List F
  terminal : Terminal terms code
  cost : List F → F → ℝ
  feasible : Budget cost
  bonds : C → ℕ
  visits : C → ℕ
  output : C → Ω → Matrix D D ℂ
  finite : ∀ c ∈ terms, Integrable (fun ω => schmidtSum (output c ω)) ξ
  charge : ∀ c ∈ terms, (∫ ω, schmidtSum (output c ω) ∂ξ) ≤
    historyMass (code c) cost * (z ^ bonds c * q ^ visits c) * R

variable [Inhabited F]

theorem Family.total (A : Family C F D ξ z q R) :
    ∑ c ∈ A.terms, historyMass (A.code c) A.cost ≤ 1 := by
  apply history_bound A.feasible (A.terms.sup fun c => (A.code c).length)
    A.terms A.code A.terminal
  exact fun _ hc => Finset.le_sup (f:=fun c => (A.code c).length) hc

theorem Family.cap (A : Family C F D ξ z q R) (h : Discounts z q)
    (hr : 0 ≤ R) (hm : 0 ≤ M)
    (reach : ∀ c ∈ A.terms, z ^ A.bonds c ≤ M ∨ q ^ A.visits c ≤ M) :
    (∑ c ∈ A.terms, ∫ ω, schmidtSum (A.output c ω) ∂ξ) ≤ M * R := by
  refine (Finset.sum_le_sum A.charge).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right
    (h.cap (l:=A.bonds) (m:=A.visits) hm (fun c _ => A.feasible.path (A.code c))
      A.total (fun _ _ => le_rfl) ?_) hr
  intro c hc
  exact (reach c hc).imp (fun h => ⟨_,le_rfl,h⟩) (fun h => ⟨_,le_rfl,h⟩)

end Monitoring.Components
