import BondMultiClockLimit
import RefineClock

/-! A single statement for separately checked physical circuits
with independent slabs and local mixed Gram comparisons. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {Ω : Type} {I J : Type*} [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

variable {μ η : ℕ → ℕ → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j 0)] [∀ j m, SFinite (μ j m)] [∀ j m, SFinite (η j m)]

open Filter Topology Refine ProbabilityTheory
variable {Λ : Type} [MeasurableSpace Λ] {κ : Kernel Λ Ω} {ρ : Measure Λ} [IsProbabilityMeasure ρ]
variable {mesh rem : ℕ → ℝ} {c t : ℝ}

set_option maxHeartbeats 750000 in
theorem clock_from_cells (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hc : 0 ≤ c) (hδ : ∀ j, 0 ≤ mesh j)
    (hs : Tendsto mesh atTop (𝓝 0)) (hr : Tendsto rem atTop (𝓝 0))
    (hξ : ξ = κ ∘ₘ ρ)
    (h0 : ∀ j l, j ≤ l → ∀ᵐ z ∂ρ, Cells (mesh j) c (κ z)
      (evolution A U N l) (evolution A U N j) t (rem j))
    (hg : ∀ j r, r ≤ N → clockLayer ends (η j r) (U j r) h ν a)
    (hi : ∀ j, independentLayers (μ j) (η j) (U j) N)
    (hz : ∀ j, μ j (N+1) = ξ) :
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
  by
    subst ξ
    exact clock_limit B h2 hh hn ha hm (refinement_of_clocks hc hδ hs hr h0) hg hi hz

end Monitoring.Bond