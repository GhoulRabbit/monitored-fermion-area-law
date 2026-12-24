import Monitoring.EnergyGrid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! A one-step test in terms of two moments, with conditioning in the
record space.  Projection onto the past separates the mean increment
from its fluctuation. There is no pointwise bound on the innovation. -/
noncomputable section
namespace Monitoring.TimeGrid
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {Ω H : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {ξ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def past (hm : m ≤ m₀) (u : Lp H 2 ξ) : Lp H 2 ξ :=
  (condExpL2 H ℝ hm u : Lp H 2 ξ)

theorem past_cross (hm : m ≤ m₀) (u x : Lp H 2 ξ)
    (hx : AEStronglyMeasurable[m] x ξ) :
    ⟪x,u - past hm u⟫ = 0 := by
  rw [real_inner_comm,inner_sub_left,past,inner_condExpL2_eq_inner_fun hm u x hx,sub_self]

theorem centered_sq (hm : m ≤ m₀) (u : Lp H 2 ξ) :
    ‖u - past hm u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hp : AEStronglyMeasurable[m] (past hm u) ξ :=
    aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm u
  have e := norm_add_sq_real (past hm u) (u - past hm u)
  rw [add_sub_cancel,past_cross hm u _ hp] at e
  linarith [sq_nonneg ‖past hm u‖]

theorem compare_increment {h c r : ℝ} (hm : m ≤ m₀) (hh : 0 < h) {x u y : Lp H 2 ξ}
    (hx : AEStronglyMeasurable[m] x ξ) (hy : ‖y‖ ≤ ‖x + u‖)
    (hu : ‖u‖ ^ 2 ≤ c * (h * ‖x‖ ^ 2 + h ^ 2) + r)
    (hp : ‖past hm u‖ ^ 2 ≤ h * (c * (h * ‖x‖ ^ 2 + h ^ 2) + r)) :
    comparison x y h (2*c) (2*r) := by
  refine ⟨h⁻¹ • past hm u,u - past hm u,?_,?_,?_⟩
  · rw [smul_inv_smul₀ hh.ne',add_assoc,add_sub_cancel]
    exact hy
  · have hm' : AEStronglyMeasurable[m] (past hm u) ξ :=
      aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm u
    rw [smul_inv_smul₀ hh.ne',inner_add_left,past_cross hm u x hx,
        past_cross hm u _ hm',zero_add]
  · have hmean : h * ‖h⁻¹ • past hm u‖ ^ 2 ≤ c * (h * ‖x‖ ^ 2 + h ^ 2) + r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
      refine le_of_mul_le_mul_left ?_ hh
      calc
        _ = ‖past hm u‖ ^ 2 := by field_simp; ring
        _ ≤ _ := hp
    linarith only [hmean,(centered_sq hm u).trans hu]

/-- Bounds on the propagated difference v and on the fresh local error w.
The mean estimates are allowed a full extra power of the time step. -/
def localBounds (hm : m ≤ m₀) (x v w : Lp H 2 ξ) (h c r : ℝ) : Prop :=
  AEStronglyMeasurable[m] x ξ ∧
    ‖v‖ ^ 2 ≤ c * h * ‖x‖ ^ 2 ∧ ‖past hm v‖ ^ 2 ≤ c * h ^ 2 * ‖x‖ ^ 2 ∧
    ‖w‖ ^ 2 ≤ c * h ^ 2 + r ∧ ‖past hm w‖ ^ 2 ≤ c * h ^ 3 + h * r

theorem add_sq {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

theorem localBounds.compare {hm : m ≤ m₀} {x v w y : Lp H 2 ξ} {h c r : ℝ}
    (a : localBounds hm x v w h c r) (hh : 0 < h) (hy : ‖y‖ ≤ ‖x + (v + w)‖) :
    comparison x y h (4*c) (4*r) := by
  obtain ⟨hx,hv,hpv,hw,hpw⟩ := a
  have he : past hm (v+w) = past hm v + past hm w := by
    unfold past
    rw [map_add]
    rfl
  rw [show 4*c = 2*(2*c) by ring,show 4*r = 2*(2*r) by ring]
  apply compare_increment hm hh hx hy
  · linarith only [add_sq v w,hv,hw]
  · rw [he]
    linarith only [add_sq (past hm v) (past hm w),hpv,hpw]

/-- A deterministic jump only needs contraction. On a time interval
the sigma algebra can be the full available past at its left endpoint. -/
def localStep (x y : Lp H 2 ξ) (h c r : ℝ) : Prop :=
  (h = 0 ∧ ‖y‖ ≤ ‖x‖) ∨
    (0 < h ∧ ∃ (s : Set.Iic m₀) (v w : Lp H 2 ξ),
      localBounds s.property x v w h c r ∧ ‖y‖ ≤ ‖x + (v+w)‖)

theorem localStep.compare {x y : Lp H 2 ξ} {h c r : ℝ}
    (a : localStep x y h c r) (hr : 0 ≤ r) :
    comparison x y h (4*c) (4*r) := by
  rcases a with ⟨rfl,hy⟩ | ⟨hh,s,v,w,hb,hy⟩
  · exact ⟨0,0,by simpa using hy,by simp,by simpa using (show 0 ≤ 4*r by positivity)⟩
  · exact hb.compare hh hy

def localGrid (u : Lp H 2 ξ) (c T δ R : ℝ) : Prop :=
  ∃ (n : ℕ) (h r : ℕ → ℝ) (x : ℕ → Lp H 2 ξ),
    x 0 = 0 ∧ x n = u ∧ (∑ i ∈ range n, h i) ≤ T ∧ (∑ i ∈ range n, r i) ≤ R ∧
    (∀ j < n, 0 ≤ h j ∧ h j ≤ 1 ∧ h j ≤ δ ∧ 0 ≤ r j) ∧
    ∀ j < n, localStep (x j) (x (j+1)) (h j) c (r j)

theorem localGrid.reaches_grid {u : Lp H 2 ξ} {c T δ R : ℝ}
    (a : localGrid u c T δ R) : reaches u (4*c) T δ (4*R) := by
  obtain ⟨n,h,r,x,h0,hu,hT,hR,hb,hs⟩ := a
  refine ⟨n,h,fun i => 4*r i,x,h0,hu,hT,?_,?_,?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  · intro j hj
    obtain ⟨ha,ha',hd,hr⟩ := hb j hj
    exact ⟨ha,ha',hd,mul_nonneg (by norm_num) hr⟩
  · exact fun j hj => (hs j hj).compare (hb j hj).2.2.2

end Monitoring.TimeGrid
