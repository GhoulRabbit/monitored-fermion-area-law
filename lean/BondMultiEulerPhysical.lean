import BondMultiConcatenate
import RefineEulerEnd

/-! The unweighted outcomes, Poisson clocks and all Wiener records are shared.
In particular the affine scheme has a complete limit for arbitrary interval length,
including the empty initial interval. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology Refine
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {k : ℕ} {J : Type} [Fintype J] {I : Type*} [DecidableEq I] [Fintype I]
    {ends : I → Occ k} {T s μ : ℝ} {W : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure ξ] in
theorem WienerInput.down (hw : WienerInput ξ W T) (hs : s ≤ T) : WienerInput ξ W s :=
  ⟨hw.meas,fun u v hu huv hv => hw.law u v hu huv (hv.trans hs),
    fun n t ht hv => hw.independent n t ht (hv.trans hs)⟩

def expRecord (P : J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) :=
  recorded (fun j => (P j).channel) W T n (activate univ)

def expSeries (N : ℕ) (P : ℕ → J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ) :=
  sequenceWord N (fun j r => expRecord (P r) W T j)

theorem euler_match (P : J → Device ends) (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hj : Joint W) (μ : ℝ) :
    Matched (physicalLaw k J ξ μ T) (expRecord P W T) (eulerRecord P W T) :=
  euler_record_comparison P hT hw hj μ (fun z n =>
    trajectory_euler _ hT (ordered_rings hT z) (hw.recorded J z) n)

theorem euler_series_match (N : ℕ) (P : ℕ → J → Device ends) (hT : 0 ≤ T)
    (hw : WienerInput ξ W T) (hj : Joint W) (μ : ℝ) :
    Matched (Measure.pi (fun _ : Fin (N+1) => physicalLaw k J ξ μ T))
      (expSeries N P W T) (eulerSeries N P W T) := by
  have hc := (euler_match (P 0) hT hw hj μ).complete 0
  obtain ⟨d⟩ : Nonempty (Sample k J Ω) := by
    by_contra he
    haveI : IsEmpty (Sample k J Ω) := not_nonempty_iff.mp he
    have hh := (hc.2 ∅ ∅).2
    have hz : physicalLaw k J ξ μ T = 0 := by ext s; rw [Set.eq_empty_of_isEmpty s]; simp
    simp [hz] at hh
  exact matched_product (η:=fun _ => physicalLaw k J ξ μ T)
    (A:=fun j r => expRecord (P r) W T j) (B:=fun j r => eulerRecord (P r) W T j)
    d (fun r _ => euler_match (P r) hT hw hj μ)

theorem arbitrary_interval_limit (P : J → Device ends) (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hj : Joint W) (μ : ℝ) :
    let ρ := physicalLaw k J ξ μ T
    ∃ K : Sample k J Ω → Mat k, Sector.complete ρ K ∧ strong ρ (expRecord P W T) K ∧
      strong ρ (eulerRecord P W T) K := by
  obtain ⟨K,hk,hs⟩ := sampled_limit hT (devices_averaged P)
    (actual_sampled hT hw (devices_implement P) (fun n => recorded_entries (devices_readable P) hj T n _) μ)
  exact ⟨K,hk,hs,(euler_match P hT hw hj μ).strong hk.1 hs⟩

end Monitoring.Bond
