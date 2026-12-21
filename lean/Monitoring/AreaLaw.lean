import Monitoring.Area

open Matrix MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J R C H : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  [Fintype H] [Inhabited H] [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CStarRing R] [NormOneClass R]
  {ξ P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} {A : Finset ℕ} {z q T α : ℝ}
  {p : Ω → ℝ} {W : J → R} {x : Ω → Rows A → J → ℝ}
  {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

/-- The entropy bound on every cut of a finite open chain. The input
    includes the grouped record expansion, its weighted budget and reach
    conditions, and the pure covariance of the extended trajectory.
    The construction of these data from the stochastic model is external. -/
theorem area_law
    (ha : 0 < α) (rangeA : ∀ i ∈ A, i < L)
    (rates : Discounts z q) (strict : z < 1) (hT : 0 ≤ T)
    (hW : Clifford W)
    (E : ∀ r, Expansion C H ξ p W (fun ω => x ω r) z q)
    (law : ∀ r, RowLaw ξ P p (fun ω => x ω r) (exponent α))
    (reach : ∀ r, Reaches (E r).pieces L A r.1.val (E r).bonds (E r).visits q T)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (x ω) (Z ω) * full (X ω) (x ω) (Z ω) =
      full (X ω) (x ω) (Z ω))
    (intS : Integrable (fun ω => entropy α (herm ω).eigenvalues) P) :
    (∫ ω, entropy α (herm ω).eigenvalues ∂P) ≤ areaBound L A α z T := by
  refine integrate_area (F := fun r ω => radius (x ω r) ^ exponent α) ha rangeA
    rates.z0 strict hT intS (fun r => (law r).power) ?_ ?_
  · filter_upwards [pure] with ω hω
    exact pure_entropy (herm ω) hω ha
  · intro r
    exact (E r).power hW rates (law r) r.1.property (rangeA _ r.1.property)
      hT (exponent_mem ha).1 (exponent_mem ha).2 (reach r)

theorem product_area_law
    (ha : 0 < α) (rangeA : ∀ i ∈ A, i < L)
    (rates : Discounts z q) (strict : z < 1) (hW : Clifford W)
    (E : ∀ r, Expansion C H ξ p W (fun ω => x ω r) z q)
    (law : ∀ r, RowLaw ξ P p (fun ω => x ω r) (exponent α))
    (join : ∀ r, ∀ c ∈ (E r).pieces, ∃ j, j < L ∧ j ∉ A ∧
      Nat.dist r.1.val j ≤ (E r).bonds c)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (x ω) (Z ω) * full (X ω) (x ω) (Z ω) =
      full (X ω) (x ω) (Z ω))
    (intS : Integrable (fun ω => entropy α (herm ω).eigenvalues) P) :
    (∫ ω, entropy α (herm ω).eigenvalues ∂P) ≤
      coefficient α * ((cuts L A).card * (z ^ exponent α / (1-z ^ exponent α))) := by
  have proof := area_law ha rangeA rates strict (show (0:ℝ) ≤ 0 from le_rfl)
    hW E law (fun r c hc => Or.inl (join r c hc)) herm pure intS
  simpa only [areaBound, Real.zero_rpow (exponent_mem ha).1.ne', mul_zero, add_zero] using proof

end Monitoring
