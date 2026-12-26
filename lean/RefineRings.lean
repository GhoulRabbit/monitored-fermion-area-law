import RefinePrefix
import RefineEvolution

/-! # Inserting all shared projections along the actual trajectory -/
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

def onGaps (f : ℝ → ℝ → ℝ) (T : ℝ) : ℝ → List (ℝ × Fin k) → ℝ
  | u,[] => f u T
  | u,(v,_)::rs => f u v + onGaps f T v rs

theorem mesh_nonneg (ht : 0 ≤ T) (l : ℕ) : 0 ≤ mesh T l := by unfold mesh; positivity

theorem mesh_small (T : ℝ) : Tendsto (mesh T) atTop (𝓝 0) := by
  unfold mesh
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul T

theorem mesh_bound (h0 : 0 ≤ u) (ht : v ≤ T) (l : ℕ) :
    mesh (v-u) l ≤ mesh T l :=
  mul_le_mul_of_nonneg_right (by linarith) (by positivity)

omit [MeasurableSpace Ω] in
theorem Segment.along (h : Segment D W lamp (mesh T l) q u K L r)
    (j : ℕ) (h0 : 0 ≤ u) (ht : u ≤ T) (hs : Ordered u T rs) :
    Segment D W lamp (mesh T l) (q+rs.length) T
      (fun ω => Refine.run D W lamp (j+l) T q u rs ω * K ω)
      (fun ω => Refine.run D W lamp l T q u rs ω * L ω)
      (r+onGaps (gapCost D j l) T u rs) := by
  induction rs generalizing K L u r q with
  | nil => exact h.dyadic j l ht (mesh_bound h0 le_rfl l)
  | cons p rs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨a,b,hv⟩ := hs.tail
    have hm := (h.dyadic j l a (mesh_bound h0 b l)).read i
    have he := ih hm (h0.trans a) b hv
    rw [List.length_cons,show q+(rs.length+1) = q+1+rs.length by omega]
    simp only [Refine.run,onGaps,Matrix.mul_assoc]
    simpa only [add_assoc] using he

theorem trajectory_realizes (D : J → Channel k)
    (ht : 0 ≤ T) (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) (j l : ℕ) :
    Realizes ξ (trajectory D W lamp T rs (j+l)) (trajectory D W lamp T rs l)
      (mesh T l) (speed D) T (onGaps (gapCost D j l) T 0 rs) := by
  have he := (Segment.initial D W lamp (mesh T l)).along j le_rfl ht hs
  simp only [zero_add, Matrix.mul_one] at he
  obtain ⟨s,n,h0,hT,hc,hg⟩ := he
  exact hg.realizes hw h0 hT.le hc (mesh_nonneg ht l)

theorem levels_zero {f : ℝ → ℝ → ℝ} (h : ∀ u v, f u v = 0) (l : ℕ) (u v : ℝ) :
    levels f l u v = 0 := by
  induction l generalizing u v with
  | zero => exact h u v
  | succ l ih => simp [levels,ih]

theorem gapCost_zero (hd : Stationary D) (j l : ℕ) (u v : ℝ) :
    gapCost D j l u v = 0 := by
  apply levels_zero
  intro a b
  apply levels_zero
  intro x y
  have he (i : J) : (D i).matrix x y - (D i).matrix a b = 0 :=
    sub_eq_zero.mpr (hd i x y a b)
  simp only [localCost,he]
  simp [size]

theorem stationary_realizes (hd : Stationary D)
    (ht : 0 ≤ T) (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T)
    {l n : ℕ} (hn : l ≤ n) :
    Realizes ξ (trajectory D W lamp T rs n) (trajectory D W lamp T rs l)
      (mesh T l) (speed D) T 0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hj
  have hr (u : ℝ) (l' : List (ℝ × Fin k)) : onGaps (gapCost D j l) T u l' = 0 := by
    induction l' generalizing u with
    | nil => exact gapCost_zero hd _ _ _ _
    | cons v l' ih =>
      obtain ⟨y,i⟩ := v
      rw [onGaps,gapCost_zero hd,ih,zero_add]
  have he := trajectory_realizes D ht hs hw j l
  rw [hr,← hj] at he
  exact he

end Monitoring.Refine
