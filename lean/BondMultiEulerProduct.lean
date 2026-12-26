import BondMultiEulerLayers
import BondMultiEulerMeas
import BondMultiModel

/-! Matching on the actual finite product measure, with the same physical
sample used by both processes on every layer. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology Bond
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {η : ℕ → Measure Ω} [∀ r, SigmaFinite (η r)]
    {k N : ℕ} {A B : ℕ → ℕ → Ω → Mat k}

def sequenceWord (N : ℕ) (A : ℕ → ℕ → Ω → Mat k) (n : ℕ) :=
  series (fun r (ω : Fin (N+1) → Ω) => A n r (ω ⟨min r N,by omega⟩)) N

theorem matched_product (d : Ω)
    (h : ∀ r ≤ N, Matched (η r) (fun j => A j r) (fun j => B j r)) :
    Matched (Measure.pi fun i : Fin (N+1) => η i.val) (sequenceWord N A) (sequenceWord N B) := by
  rw [← prefixLaw_full N η d]
  let W := fun j r (ω : Fin (N+1) → Ω) => A j r (ω ⟨min r N,by omega⟩)
  let V := fun j r (ω : Fin (N+1) → Ω) => B j r (ω ⟨min r N,by omega⟩)
  apply matched_layers (W:=W) (V:=V) (Q:=recordLaw N η)
  · intro r hr
    exact (h r hr).pull (eval_diagonal (η r) ⟨min r N,by omega⟩)
  intro n
  have he : pairedWord W V n = liftLayer N (pairedWord A B n) := by
    funext r u ω
    simp only [pairedWord,V,W,liftLayer]
    split <;> rfl
  rw [he]
  exact product_independent N η d _

end Monitoring.Refine

namespace Monitoring.Bond
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology Refine
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {k : ℕ} {J : Type} [Fintype J] {I : Type*} [DecidableEq I] [Fintype I]
    {ends : I → Occ k} {T μ : ℝ} {W : ℝ → Ω → ℝ}

def eulerSeries (N : ℕ) (P : ℕ → J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ) :=
  sequenceWord N (fun j r => eulerRecord (P r) W T j)

theorem euler_record_comparison (P : J → Device ends) (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hj : Joint W) (μ : ℝ)
    (h : ∀ (z : Clock k) (n : ℕ),
      AlmostPaired (recordKernel J ξ (number_measurable k) z)
        (trajectory (fun j => (P j).spec) (watch W) label T (rings T z) n)
        (eulerTrajectory (fun j => (P j).spec) (watch W) label T (rings T z) n)
        (err (fun j => (P j).spec) T n)) :
    Matched (physicalLaw k J ξ μ T)
      (fun n => recorded (fun j => (P j).channel) W T n (activate univ)) (eulerRecord P W T) := by
  refine ⟨_,err_tendsto (fun j => (P j).spec) T,fun n => ?_⟩
  have hl := eulerRecord_entries P hj T n
  have hr := actual_sampled hT hw (devices_implement P)
    (fun n => recorded_entries (devices_readable P) hj T n _) μ
  apply average_almost (κ:=recordKernel J ξ (number_measurable k))
    (ρ:=allClocks k (μ*T).toNNReal) (hr.1 n) hl
  filter_upwards [hr.2] with z hz
  apply (h z n).congr (hr.1 n) hl (hz.2.2 n)
  filter_upwards [recordKernel_fst (J:=J) (ξ:=ξ) (number_measurable k) z] with v hv
  rw [eulerRecord,hv]

end Monitoring.Bond
