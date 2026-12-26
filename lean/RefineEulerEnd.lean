import RefineEulerPrefix

/-! # Uniform comparison with the left-endpoint channelwise Itô product.

The error depends only on the mesh, elapsed time, dimension and deterministic
coefficient caps. Arbitrarily many repeated projection times cost zero.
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

omit [MeasurableSpace Ω] in
theorem EulerPrefix.dyadic (h : EulerPrefix D W lamp δ q u K L)
    (l : ℕ) (hu : u ≤ v) (hw : mesh (v-u) l ≤ δ) :
    EulerPrefix D W lamp δ q v (fun ω => Refine.dyadic D W l u v ω * K ω)
      (fun ω => eulerDyadic D W l u v ω * L ω) := by
  induction l generalizing K L u v with
  | zero =>
    simp only [mesh,pow_zero,mul_one] at hw
    exact h.step hu hw
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := mid_bounds hu
    have he : mesh ((v-u)/2) l ≤ δ := by
      rw [mesh,pow_succ] at hw
      rw [mesh]
      linarith only [hw]
    have h₃ := ih h h₁ (by rw [half_left]; exact he)
    have h₄ := ih h₃ h₂ (by rw [half_right]; exact he)
    simp only [Refine.dyadic,eulerDyadic,Matrix.mul_assoc]
    exact h₄

omit [MeasurableSpace Ω] in
theorem EulerPrefix.along (h : EulerPrefix D W lamp (mesh T l) q u K L)
    (h0 : 0 ≤ u) (ht : u ≤ T) (hs : Ordered u T rs) :
    EulerPrefix D W lamp (mesh T l) (q+rs.length) T
      (fun ω => Refine.run D W lamp l T q u rs ω * K ω)
      (fun ω => eulerRun D W lamp l T q u rs ω * L ω) := by
  induction rs generalizing K L u q with
  | nil => exact h.dyadic l ht (mesh_bound h0 le_rfl l)
  | cons p rs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨a,b,hv⟩ := hs.tail
    have hm := (h.dyadic l a (mesh_bound h0 b l)).read i
    have he := ih hm (h0.trans a) b hv
    rw [List.length_cons,show q+(rs.length+1) = q+1+rs.length by omega]
    simp only [Refine.run,eulerRun,Matrix.mul_assoc]
    exact he

theorem trajectory_euler (D : J → Channel k)
    (ht : 0 ≤ T) (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) (l : ℕ) :
    AlmostPaired ξ (trajectory D W lamp T rs l) (eulerTrajectory D W lamp T rs l)
      (err D T l) := by
  have he := (EulerPrefix.initial D W lamp (mesh T l)).along le_rfl ht hs
  simp only [zero_add,Matrix.mul_one] at he
  exact he.estimate hw


end Monitoring.Refine
