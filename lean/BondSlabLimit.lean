import BondCompleteLayers
import BondGateBound

/-! All positive orders in the limiting instrument. The two-copy
argument starts with graph-supported gate lists, independent layer
records, and deterministic-input prices for one layer at a time.
Completeness is checked only on the physical switch of each layer. -/

noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {I Ω J C H P : Type*} [DecidableEq C] [DecidableEq I]
    [DecidableEq H] [DecidableEq P] [Fintype I] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {d : ℕ → ℕ} {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)} {paint : Fin (m+n) → Bool} {order : List (Fin (m+n))}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

variable {μ η : ℕ → ℕ → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j 0)] [∀ j m, SFinite (μ j m)] [∀ j m, SFinite (η j m)]

set_option maxHeartbeats 750000 in
theorem slab_limit (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ (evolution A U N))
    (hc : ∀ j r, r ≤ N → Sector.complete (η j r) (stage (A j) (U j) r))
    (hl : order.Nodup) (hall : order.toFinset = univ)
    (hg : ∀ j r, gates ends (U j r))
    (he : ∀ j r, r ≤ N → ∀ y, entrywise (U j r y))
    (hi : ∀ j, independentLayers (μ j) (η j) (U j) N)
    (hz : ∀ j, μ j (N+1) = ξ)
    (hp : ∀ j, layerPrice J ends (A j) (U j) N (η j) x h ν a)
    (rows : ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
      ∀ j, RowsData C I (Fin (m+n)) H P ends paint d m n (N+1) x h ν a ξ
        (fun ω => evolution A U N j ω * Y)) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends paint).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^d i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hc' (j : ℕ) : Sector.complete ξ (evolution A U N j) := by
    rw [← hz j]
    exact complete_layers (hi j) (hc j)
  exact switched_grid h2 hh hn ha hm h0 hc' hl hall hg he hi hz hp rows

end Monitoring.Bond
