import Monitoring.History
import Monitoring.Clifford
import Monitoring.RowDecay

open Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J R C H : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  [Fintype H] [Inhabited H] [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CStarRing R] [NormOneClass R]

/-- Data at one fixed source Majorana. The linear functional for c
    includes the initial Majorana and takes the imaginary part of the
    pairing with the grouped, unnormalized output operator. The external
    Majorana is the argument of that functional. -/
structure Expansion (C H : Type*) [Fintype H] (ξ : Measure Ω) (p : Ω → ℝ)
    (W : J → R) (x : Ω → J → ℝ) (z q : ℝ) where
  pieces : Finset C
  path : C → List H
  steps : ℕ
  limit : ∀ c ∈ pieces, (path c).length ≤ steps
  done : Terminal pieces path
  price : List H → H → ℝ
  bound : Budget price
  bonds : C → ℕ
  visits : C → ℕ
  eval : C → Ω → R →ₗ[ℝ] ℝ
  majorant : C → Ω → ℝ
  decomp : ∀ᵐ ω ∂ξ, ∀ j, p ω * x ω j = ∑ c ∈ pieces, eval c ω (W j)
  pos : ∀ᵐ ω ∂ξ, ∀ c ∈ pieces, 0 ≤ majorant c ω
  pairing : ∀ᵐ ω ∂ξ, ∀ c ∈ pieces, ∀ U, eval c ω U ≤ ‖U‖ * majorant c ω
  finite : ∀ c ∈ pieces, Integrable (majorant c) ξ
  estimate : ∀ c ∈ pieces, (∫ ω, majorant c ω ∂ξ) ≤
    historyMass (path c) price * (z ^ bonds c * q ^ visits c)

/-- The physical expectation equals the record integral weighted by
    the Born density. Only measurability, integrability and this change
    of measure are required here. -/
structure RowLaw (ξ P : Measure Ω) (p : Ω → ℝ) (x : Ω → J → ℝ) (δ : ℝ) : Prop where
  physical : Integrable (fun ω => radius (x ω)) P
  power : Integrable (fun ω => radius (x ω) ^ δ) P
  weighted : Integrable (fun ω => p ω * radius (x ω)) ξ
  born : (∫ ω, radius (x ω) ∂P) = ∫ ω, p ω * radius (x ω) ∂ξ

variable {ξ P : Measure Ω} {p : Ω → ℝ} {W : J → R} {x : Ω → J → ℝ}
  {z q T δ : ℝ} {L i : ℕ} {A : Finset ℕ}

omit [Inhabited H] in
theorem Expansion.row (E : Expansion C H ξ p W x z q)
    (hW : Clifford W) (law : RowLaw ξ P p x δ) :
    (∫ ω, radius (x ω) ∂P) ≤ ∑ c ∈ E.pieces, ∫ ω, E.majorant c ω ∂ξ := by
  apply integral_row (f := fun c ω j => E.eval c ω (W j))
    E.decomp E.pos _ E.finite (fun _ _ => le_rfl) law.weighted law.born
  filter_upwards [E.pairing] with ω hw
  exact fun c hc y => hW.test (E.eval c ω) (hw c hc) y

theorem Expansion.coherence (E : Expansion C H ξ p W x z q)
    (hW : Clifford W) (h : Discounts z q) (law : RowLaw ξ P p x δ)
    {d t : ℕ} (hit : ∀ c ∈ E.pieces, d ≤ E.bonds c ∨ t ≤ E.visits c) :
    (∫ ω, radius (x ω) ∂P) ≤ max (z ^ d) (q ^ t) :=
  (E.row hW law).trans <| h.either (fun c _ => E.bound.path (E.path c))
    (history_bound E.bound E.steps E.pieces E.path E.done E.limit) E.estimate hit

theorem Expansion.power [IsProbabilityMeasure P] (E : Expansion C H ξ p W x z q)
    (hW : Clifford W) (h : Discounts z q) (law : RowLaw ξ P p x δ)
    (hi : i ∈ A) (hi' : i < L) (hT : 0 ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1)
    (reach : Reaches E.pieces L A i E.bonds E.visits q T) :
    (∫ ω, radius (x ω) ^ δ ∂P) ≤ max (profile L A (z ^ δ) i) (T ^ δ) :=
  h.power_cap hi hi' hT hd hd' (fun c _ => E.bound.path (E.path c))
    (history_bound E.bound E.steps E.pieces E.path E.done E.limit)
    E.estimate reach (Filter.Eventually.of_forall fun _ => radius_nonneg _)
    law.physical law.power (E.row hW law)

end Monitoring
