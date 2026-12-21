import Monitoring.GraphIntegral
import Monitoring.GraphRow

open Matrix MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J R C H E : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  [Fintype H] [Inhabited H] [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CStarRing R] [NormOneClass R] [DecidableEq E]
  {ξ P : Measure Ω} [IsProbabilityMeasure P]
  {A : Finset ℕ} {cut : Finset E} {z q T α y : ℝ}
  {p : Ω → ℝ} {W : J → R} {x : Ω → Rows A → J → ℝ}
  {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

/-- No degree or growth assumption is needed in this implication.
    The input must supply the local exploration and the re-rooted
    exploration. At order at least 1/2 the shell term vanishes. -/
theorem graph_area (ha : 0 < α) (hT : 0 ≤ T) (rates : Discounts z q)
    (hq : 0 < q) (hq' : q < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (hW : Clifford W) (d : ℕ → ℝ)
    (hd : ∀ i ∈ A, 0 ≤ d i ∧ d i ≤ 1)
    (F : ∀ r, Expansion C H ξ p W (fun ω => x ω r) z q)
    (law : ∀ r, RowLaw ξ P p (fun ω => x ω r) (exponent α))
    (D : Anchors C H E A cut q y)
    (label : ∀ r, Rebased (F r) D r.1.val (d r.1.val) T)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (x ω) (Z ω) * full (X ω) (x ω) (Z ω) =
      full (X ω) (x ω) (Z ω))
    (intS : Integrable (fun ω => entropy α (herm ω).eigenvalues) P) :
    (∫ ω, entropy α (herm ω).eigenvalues ∂P) ≤
      coefficient α * graphBound A (exponent α) T (cut.card * boundaryPrice q y) d := by
  apply graph_integral ha hT hd (fun i _ => D.bill_nonneg i)
    (D.sum_bill hq hq' hy hy') herm pure intS
    (fun r => (law r).physical) (fun r => (law r).power)
  intro r
  exact graph_row (F r) D hW rates (law r) (hd _ r.1.property).1 hT (label r)

theorem graph_large_order (ha : 1/2 ≤ α) (d : ℕ → ℝ) (B : ℝ) :
    coefficient α * graphBound A (exponent α) T B d = B + A.card*T := by
  have h : exponent α = 1 := min_eq_left (by linarith)
  rw [coefficient, h, prefactor, if_neg (not_lt.mpr ha), Real.rpow_one, graph_one]
  ring

end Monitoring
