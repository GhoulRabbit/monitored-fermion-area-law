import RowLimit
import RowDistance

/-! The fixed cut, a canonical enumeration of all sites, and the capped
graph distance give a full instantiation of the spatial hypotheses. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {I Ω J : Type*} [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

variable {μ η : ℕ → ℕ → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j 0)] [∀ j m, SFinite (μ j m)] [∀ j m, SFinite (η j m)]

set_option maxHeartbeats 750000 in
theorem row_depth_limit (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ (evolution A U N))
    (hc : ∀ j r, r ≤ N → Sector.complete (η j r) (stage (A j) (U j) r))
    (hg : ∀ j r, gates ends (U j r))
    (he : ∀ j r, r ≤ N → ∀ y, entrywise (U j r y))
    (hi : ∀ j, independentLayers (μ j) (η j) (U j) N)
    (hz : ∀ j, μ j (N+1) = ξ)
    (hp : ∀ j, layerPrice J ends (A j) (U j) N (η j) x h ν a)
    (hp₁ : ∀ j, Row.layerPrice ends (A j) (U j) N (η j) x h ν a) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends (Row.paint m n)).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^Row.depth m n ends B i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β :=
  row_limit h2 hh hn ha hm h0 hc (nodup_toList univ) (toList_toFinset univ)
    hg he hi hz hp hp₁ (Row.depth_distances m n ends B)

end Monitoring.Bond
