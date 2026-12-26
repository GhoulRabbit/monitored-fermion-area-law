import BondMultiTimeCost

/-! A fixed time t consists of one initial interval and M complete slabs.
When M=0 there is no fictitious layer or readout. -/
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

variable {k M : ℕ}

def fullWord (A : ℕ → ℕ → Ω → Mat k) :
    (M : ℕ) → ℕ → (Fin M → Ω) → Mat k
  | 0 => fun _ _ => 1
  | N+1 => sequenceWord N A

def joinedWord (M : ℕ) (A : ℕ → Ω → Mat k) (B : ℕ → ℕ → Ω → Mat k)
    (j : ℕ) (p : Ω × (Fin M → Ω)) := fullWord B M j p.2 * A j p.1

abbrev fullLaw (M k : ℕ) (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (μ T : ℝ) := Measure.pi (fun _ : Fin M => physicalLaw k J ξ μ T)

abbrev intervalLaw (M k : ℕ) (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (μ s T : ℝ) := (physicalLaw k J ξ μ s).prod (fullLaw M k J ξ μ T)

theorem empty_full_probability (k : ℕ) (J : Type) [Fintype J] (ξ : Measure Ω)
    [IsProbabilityMeasure ξ] (μ T : ℝ) : IsProbabilityMeasure (fullLaw 0 k J ξ μ T) := by
  constructor
  have he : (Set.univ : Set (Fin 0 → Sample k J Ω)) =
      Set.univ.pi (fun _ => Set.univ) := by ext; simp [Set.mem_pi]
  rw [he,fullLaw,Measure.pi_pi]
  simp

omit [Nonempty J] [NeZero (m+n)] in
theorem full_euler_match (M : ℕ) (P : ℕ → J → Device ends) (hT : 0 ≤ T)
    (hw : WienerInput ξ W T) (hj : Joint W) (μ : ℝ) :
    Matched (fullLaw M (m+n) J ξ μ T)
      (fullWord (fun j r => expRecord (P r) W T j) M)
      (fullWord (fun j r => eulerRecord (P r) W T j) M) := by
  cases M with
  | zero =>
    haveI := empty_full_probability (m+n) J ξ μ T
    exact ⟨fun _ => 0,tendsto_const_nhds,fun _ => almost_self (one_complete _)⟩
  | succ N => exact euler_series_match N P hT hw hj μ

omit [Nonempty J] [NeZero (m+n)] in
theorem joined_euler_match (M : ℕ) (G : J → Device ends) (P : ℕ → J → Device ends)
    (hs : 0 ≤ s) (hs' : s ≤ T) (hw : WienerInput ξ W T) (hj : Joint W) (μ : ℝ) :
    Matched (intervalLaw M (m+n) J ξ μ s T)
      (joinedWord M (expRecord G W s) (fun j r => expRecord (P r) W T j))
      (joinedWord M (eulerRecord G W s) (fun j r => eulerRecord (P r) W T j)) :=
  (euler_match G hs (hw.down hs') hj μ).prod (full_euler_match M P (hs.trans hs') hw hj μ)

end Monitoring.Bond
