import RefineProbe
import RefineSimEnd
import BondMultiEulerStrong

/-! # The explicit integral sums converge to the physical record in matrix L².

The theorem is conditional on a finite sequence of projection times.
The comparison is uniform over such sequences and uses the unnormalized
counting law at every projection. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

def itoSum (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (rs : List (ℝ × Fin k)) (n : ℕ) (ω : Ω) : Mat k :=
  1 + recordSum D W lamp ω n T 0 0 rs 1

omit [MeasurableSpace Ω] in
theorem itoSum_eq (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (rs : List (ℝ × Fin k)) :
    itoSum D W lamp T rs = simTrajectory D W lamp T rs := by
  funext n ω
  exact (simTrajectory_left D W lamp ω T rs n).symm

theorem itoSum_error (D : J → Channel k) (ht : 0 ≤ T)
    (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) (l : ℕ) :
    ∃ x : MatrixError k ξ,
      (∀ᵐ ω ∂ξ, ∀ i j, trajectory D W lamp T rs l ω i j -
        itoSum D W lamp T rs l ω i j = x ω (i,j)) ∧
      ‖x‖ ^ 2 ≤ 3 * dim k * simErr D T l := by
  rw [itoSum_eq]
  exact (trajectory_sim D ht hs hw l).error

theorem itoSum_limit (ht : 0 ≤ T) (hd : Averaged D)
    (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) :
    ∃ K : Ω → Mat k, Sector.complete ξ K ∧
      strong ξ (trajectory D W lamp T rs) K ∧
      strong ξ (itoSum D W lamp T rs) K := by
  have hc := trajectory_compared ht hd hs hw
  obtain ⟨K,hk,hl⟩ := hc.refinement.limit hc.complete
  have hm : Matched ξ (trajectory D W lamp T rs) (simTrajectory D W lamp T rs) :=
    ⟨_,simErr_tendsto D T,trajectory_sim D ht hs hw⟩
  rw [itoSum_eq]
  exact ⟨K,hk,hl,hm.strong hk.1 hl⟩


end Monitoring.Refine
