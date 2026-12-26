import BondMultiAtTime
import BondMultiSimMeas
import RefineSimEnd

/-! Simultaneous Euler updates on every dyadic subinterval of the complete
physical clock process. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology Refine
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {k : ℕ} {J : Type} [Fintype J] {I : Type*} [DecidableEq I] [Fintype I]
    {ends : I → Occ k} {T μ : ℝ} {W : ℝ → Ω → ℝ}


theorem sim_record_comparison (P : J → Device ends) (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hj : Joint W) (μ : ℝ)
    (h : ∀ (z : Clock k) (n : ℕ),
      AlmostPaired (recordKernel J ξ (number_measurable k) z)
        (trajectory (fun j => (P j).spec) (watch W) label T (rings T z) n)
        (simTrajectory (fun j => (P j).spec) (watch W) label T (rings T z) n)
        (simErr (fun j => (P j).spec) T n)) :
    Matched (physicalLaw k J ξ μ T)
      (fun n => recorded (fun j => (P j).channel) W T n (activate univ)) (simRecord P W T) := by
  refine ⟨_,simErr_tendsto (fun j => (P j).spec) T,fun n => ?_⟩
  have hl := simRecord_entries P hj T n
  have hr := actual_sampled hT hw (devices_implement P)
    (fun n => recorded_entries (devices_readable P) hj T n _) μ
  apply average_almost (κ:=recordKernel J ξ (number_measurable k))
    (ρ:=allClocks k (μ*T).toNNReal) (hr.1 n) hl
  filter_upwards [hr.2] with z hz
  apply (h z n).congr (hr.1 n) hl (hz.2.2 n)
  filter_upwards [recordKernel_fst (J:=J) (ξ:=ξ) (number_measurable k) z] with v hv
  rw [simRecord,hv]


theorem sim_match (P : J → Device ends) (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hj : Joint W) (μ : ℝ) :
    Matched (physicalLaw k J ξ μ T) (expRecord P W T) (simRecord P W T) :=
  sim_record_comparison P hT hw hj μ (fun z n =>
    trajectory_sim _ hT (ordered_rings hT z) (hw.recorded J z) n)


variable {m n : ℕ} {edges : I → Occ (m+n)} {s a t : ℝ}

theorem full_sim_match (M : ℕ) (P : ℕ → J → Device edges) (hT : 0 ≤ T)
    (hw : WienerInput ξ W T) (hj : Joint W) (μ : ℝ) :
    Matched (fullLaw M (m+n) J ξ μ T)
      (fullWord (fun j r => expRecord (P r) W T j) M)
      (fullWord (fun j r => simRecord (P r) W T j) M) := by
  cases M with
  | zero =>
    haveI := empty_full_probability (m+n) J ξ μ T
    exact ⟨fun _ => 0,tendsto_const_nhds,fun _ => almost_self (one_complete _)⟩
  | succ N =>  
    have hc := (sim_match (P 0) hT hw hj μ).complete 0
    obtain ⟨d⟩ : Nonempty (Sample (m+n) J Ω) := by
      by_contra he
      haveI : IsEmpty (Sample (m+n) J Ω) := not_nonempty_iff.mp he
      have hh := (hc.2 ∅ ∅).2
      have hz : physicalLaw (m+n) J ξ μ T = 0 := by ext s; rw [Set.eq_empty_of_isEmpty s]; simp
      simp [hz] at hh
    exact matched_product (η:=fun _ => physicalLaw (m+n) J ξ μ T)
      (A:=fun j r => expRecord (P r) W T j) (B:=fun j r => simRecord (P r) W T j)
      d (fun r _ => sim_match (P r) hT hw hj μ)


def simultaneous (G : J → Device edges) (P : ℕ → J → Device edges)
    (W : ℝ → Ω → ℝ) (a t : ℝ) :=
  joinedWord (countSlabs a t) (simRecord G W (initialSpan a t))
    (fun j r => simRecord (P r) W (1/(2*a)) j)

theorem time_sim_match (G : J → Device edges) (P : ℕ → J → Device edges)
    (ha : 0 < a) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W) (μ : ℝ) :
    Matched (timeLaw (m+n) J ξ μ a t) (exponentials G P W a t) (simultaneous G P W a t) := by
  obtain ⟨hs,hs',_⟩ := span_valid ha ht
  exact (sim_match G hs (hw.down hs') hj μ).prod
    (full_sim_match _ P (hs.trans hs') hw hj μ)

end Monitoring.Bond
