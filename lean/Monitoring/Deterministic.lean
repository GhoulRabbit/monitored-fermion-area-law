import Monitoring.Prices
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

open Real Filter Topology
noncomputable section
namespace Monitoring

def activity (D h u t : ℝ) := 16*u*D*(exp (2*h*t) - 1)

/-- One edge has a first-order transition costing 2ht with two
    continuations, plus a remainder with up to four continuations. -/
def detStep (D h a u v t : ℝ) :=
  let x := activity D h u t
  exp (v*t) * (exp (-a*t) + 4*u*D*(exp (2*h*t) - 1 - h*t) + x^2/(1-x))

variable {D h a u v : ℝ}

theorem choose_weights (hd : 1 ≤ D) (hh : 0 ≤ h) (gap : 4*D*h < a) :
    ∃ u v : ℝ, 1 < u ∧ 0 < v ∧ v + 4*u*D*h < a := by
  let b := 4*D*h
  have hp : 0 < D := by linarith
  have hb : 0 < b+1 := by unfold b; positivity
  let ε := (a-b)/(2*(b+1))
  have ge : b < a := gap
  have he : 0 < ε := div_pos (sub_pos.mpr ge) (by positivity)
  have E : ε * (2*(b+1)) = a-b := div_mul_cancel₀ _ (by positivity)
  refine ⟨1+ε, (a-b)/2, by linarith, by linarith, ?_⟩
  change (a-b)/2 + 4*(1+ε)*D*h < a
  unfold b at E ge ⊢
  linarith

lemma exp_line (b : ℝ) : HasDerivAt (fun t : ℝ => exp (b*t)) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul b).exp

theorem activity_slope (D h u : ℝ) :
    HasDerivAt (activity D h u) (16*u*D*(2*h)) 0 := by
  exact ((exp_line (2*h)).sub_const 1).const_mul _

@[simp] lemma activity_zero (D h u : ℝ) : activity D h u 0 = 0 := by
  simp [activity]

@[simp] lemma step_zero (D h a u v : ℝ) : detStep D h a u v 0 = 1 := by
  simp [detStep]

theorem det_slope (D h a u v : ℝ) :
    HasDerivAt (detStep D h a u v) (v - a + 4*u*D*h) 0 := by
  have dx := activity_slope D h u
  have dlin := (hasDerivAt_id' (0:ℝ)).const_mul h
  have dy := (((exp_line (2*h)).sub_const 1).sub dlin).const_mul (4*u*D)
  have tail := (dx.pow 2).div (dx.const_sub 1) (by simp)
  have total := (exp_line v).mul (((exp_line (-a)).add dy).add tail)
  convert total using 1
  simp
  ring

theorem small_step (gap : v + 4*u*D*h < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), detStep D h a u v t < 1 ∧
      activity D h u t < 1 ∧ exp (v*t) < 21/20 := by
  have dv := (det_slope D h a u v).tendsto_slope_zero_right
  have dx := (activity_slope D h u).continuousAt.continuousWithinAt (s := Set.Ioi 0)
  have de := (exp_line v).continuousAt.continuousWithinAt (s := Set.Ioi 0)
  have b : v - a + 4*u*D*h < 0 := by linarith
  have x0 : activity D h u 0 < 1 := by simp
  have e0 : exp (v*0) < 21/20 := by norm_num
  filter_upwards [dv.eventually (gt_mem_nhds b), dx.eventually (gt_mem_nhds x0),
      de.eventually (gt_mem_nhds e0), self_mem_nhdsWithin] with t d x e pos
  have ht : 0 < t := pos
  have dt : t⁻¹ * (detStep D h a u v t - 1) < 0 := by
    simpa only [smul_eq_mul, zero_add, step_zero, Set.mem_Iio] using d
  exact ⟨sub_neg.mp (neg_of_mul_neg_right dt (inv_nonneg.mpr ht.le)), x, e⟩

theorem deterministic (hd : 1 ≤ D) (hh : 0 ≤ h) (gap : 4*D*h < a) :
    ∃ u v τ : ℝ, 1 < u ∧ 0 < v ∧ 0 < τ ∧ detStep D h a u v τ < 1 ∧
      activity D h u τ < 1 ∧ exp (v*τ) < 21/20 := by
  obtain ⟨s,t,hs,ht,eq⟩ := choose_weights hd hh gap
  obtain ⟨τ, hτ, q⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioi 0).and
      (small_step eq)).exists
  exact ⟨s, t, τ, hs, ht, hτ, q⟩
end Monitoring
