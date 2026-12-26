import RefineSchedule
import RefineClock
import BondPhysical

/-!
# Construction of the limiting physical instrument

Two resolutions need only admit their joint finite-dimensional record
description conditional on the finite clock history. The coefficient
budget and the mesh are deterministic. No local L² estimate, limiting
matrix or Itô solution is supplied.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open ProbabilityTheory
variable {Z : ℕ → Ω → Mat k} {δ C t r : ℝ}

def ClockRealizes (ξ : Measure Ω) (K L : Ω → Mat k) (δ C t r : ℝ) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (κ : Kernel Λ Ω),
    IsProbabilityMeasure ρ ∧ ξ = κ ∘ₘ ρ ∧ ∀ᵐ a ∂ρ, Realizes (κ a) K L δ C t r

theorem ClockRealizes.paired (h : ClockRealizes ξ K L δ C t r) (hδ : 0 ≤ δ) :
    Paired ξ K L (total k C δ t r) := by
  obtain ⟨Λ,m,ρ,κ,hρ,rfl,ha⟩ := h
  obtain ⟨_,hx⟩ := ha.exists
  exact average_paired hx.1 hx.2.1 (ha.mono fun _ hv => hv.paired hδ)

theorem ClockRealizes.error (h : ClockRealizes ξ K L δ C t r) (hδ : 0 ≤ δ) :
    ∃ x : MatrixError k ξ, (∀ᵐ ω ∂ξ, ∀ i j, K ω i j - L ω i j = x ω (i,j)) ∧
      ‖x‖ ^ 2 ≤ 2 * dim k * total k C δ t r := (h.paired hδ).error

structure Resolution (ξ : Measure Ω) (Z : ℕ → Ω → Mat k) where
  C : ℝ
  T : ℝ
  mesh : ℕ → ℝ
  rem : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ mesh n
  small : Tendsto mesh atTop (𝓝 0)
  coefficients : Tendsto rem atTop (𝓝 0)
  records : ∀ n m, n ≤ m → ClockRealizes ξ (Z m) (Z n) (mesh n) C T (rem n)

def Resolution.refinement (h : Resolution ξ Z) : Refinement ξ Z :=
  refinement_of_cross (E:=fun n => total k h.C (h.mesh n) h.T (h.rem n))
    (by simpa [total] using ((((h.small.const_mul (cellRate k h.C)).mul_const h.T).add
      h.coefficients).const_mul (dim k ^ 2)))
    (fun n m hnm => (h.records n m hnm).paired (h.nonneg n))

theorem Resolution.limit (h : Resolution ξ Z) :
    ∃ K : Ω → Mat k, Sector.complete ξ K ∧ strong ξ Z K :=
  h.refinement.limit fun n => ((h.records n n le_rfl).paired (h.nonneg n)).left

open Bond
variable {I : Type*} [DecidableEq I] {m n N : ℕ} {A : ℕ → ℕ → Finset I}
    {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

def refinement_of_records (h : Resolution ξ (evolution A U N)) :
    Refinement ξ (evolution A U N) := h.refinement

theorem evolution_limit (h : Resolution ξ (evolution A U N)) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K := h.limit

end Monitoring.Refine
