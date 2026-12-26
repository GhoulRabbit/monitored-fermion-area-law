import BondMultiSimPhysical
import RefineProbe

/-! Simultaneous, basis-free Euler sums for the actual stochastic record.
Every channel on one subinterval acts on the same left endpoint.
Projections at coincident events remain individual operations. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

def itoRecord (G : J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ)
    (l : ℕ) (v : Sample (m+n) J Ω) : Mat (m+n) :=
  1 + recordSum (fun i => (G i).spec) (watch W) label v l T 0 0 (rings T v.1) 1

def itoSums (G : J → Device ends) (P : ℕ → J → Device ends)
    (W : ℝ → Ω → ℝ) (a t : ℝ) :=
  joinedWord (countSlabs a t) (itoRecord G W (initialSpan a t))
    (fun j r => itoRecord (P r) W (1/(2*a)) j)

omit [Nonempty J] [Fintype I] [DecidableEq I] [NeZero (m+n)] [MeasurableSpace Ω] in
theorem itoRecord_eq (G : J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ) :
    itoRecord G W T = simRecord G W T := by
  funext l v
  exact (simTrajectory_left (fun i => (G i).spec) (watch W) label v T (rings T v.1) l).symm

omit [Nonempty J] [Fintype I] [DecidableEq I] [NeZero (m+n)] [MeasurableSpace Ω] in
theorem itoSums_eq (G : J → Device ends) (P : ℕ → J → Device ends)
    (W : ℝ → Ω → ℝ) (a t : ℝ) :
    itoSums G P W a t = simultaneous G P W a t := by
  simp only [itoSums,simultaneous,itoRecord_eq]

omit [Nonempty J] [NeZero (m+n)] in
theorem ito_convergence (G : J → Device ends) (P : ℕ → J → Device ends)
    (ha : 0 < a) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W) (μ : ℝ)
    {K : window (m+n) J Ω a t → Mat (m+n)} (hk : entrywise K)
    (hs : strong (timeLaw (m+n) J ξ μ a t) (exponentials G P W a t) K) :
    strong (timeLaw (m+n) J ξ μ a t) (itoSums G P W a t) K := by
  rw [itoSums_eq]
  exact (time_sim_match G P ha ht hw hj μ).strong hk hs

end Monitoring.Bond
