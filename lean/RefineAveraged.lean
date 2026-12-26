import RefineEnergyClock
import RefineDisintegrate

/-!
# Bounded time-dependent coefficients, repeated rings and all meshes

Dyadic refinement is proved directly from midpoint additivity of
integrated coefficients. It does not require strong continuity in time
or any common rate of approximation across clock histories.
-/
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
open ProbabilityTheory

theorem trajectory_compared (ht : 0 ≤ T) (hd : Averaged D)
    (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) :
    Compared ξ (trajectory D W lamp T rs) := by
  refine ⟨fun l => total k (speed D) (mesh T l) T (tailCost D T rs l),?_,?_⟩
  · simpa [total] using ((((mesh_small T).const_mul (cellRate k (speed D))).mul_const T).add
      (hd.tail_limit ht hs)).const_mul (dim k ^ 2)
  intro l n hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hj
  rw [hj]
  apply ((trajectory_realizes D ht hs hw j l).paired (mesh_nonneg ht l)).mono
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hd.history_bound ht hs j l)) (sq_nonneg _)

variable {Λ : Type} [MeasurableSpace Λ] {ρ : Measure Λ} [IsProbabilityMeasure ρ]
    {κ : Kernel Λ Ω} {R : Λ → List (ℝ × Fin k)} {Z : ℕ → Ω → Mat k}

theorem sampled_compared (ht : 0 ≤ T) (hd : Averaged D)
    (h : Sampled D W lamp T R ρ κ Z) : Compared (κ ∘ₘ ρ) Z := by
  apply average_compared
  filter_upwards [h.2] with a ha
  exact (trajectory_compared ht hd ha.1 ha.2.1).replace_ae h.1 ha.2.2

def sampled_refinement (ht : 0 ≤ T) (hd : Averaged D)
    (h : Sampled D W lamp T R ρ κ Z) : Refinement (κ ∘ₘ ρ) Z :=
  (sampled_compared ht hd h).refinement

theorem sampled_limit (ht : 0 ≤ T) (hd : Averaged D)
    (h : Sampled D W lamp T R ρ κ Z) :
    ∃ K : Ω → Mat k, Sector.complete (κ ∘ₘ ρ) K ∧ strong (κ ∘ₘ ρ) Z K :=
  (sampled_refinement ht hd h).limit (sampled_compared ht hd h).complete

end Monitoring.Refine
