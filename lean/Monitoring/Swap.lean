import Monitoring.Marks
import Monitoring.LogMean

open Finset Real MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω C H E : Type*} [MeasurableSpace Ω] [Fintype H] [Inhabited H]
  [DecidableEq E] {ξ P : Measure Ω} [IsProbabilityMeasure P]
  {s : Finset C} {A : Finset ℕ} {cut : Finset E} {v : C → ℝ}
  {Z S : Ω → ℝ} {T q x : ℝ}

theorem chain_parameter (hx : 0 ≤ x) (hx' : x < 1) (hq : q < 1) :
    let y := x / ((1-x)^2+x)
    0 ≤ y ∧ y < 1 ∧ y/(1-y) = x/(1-x)^2 ∧
    boundaryPrice q y = 2*x/((1-x)^2*(1-q)) := by
  have a : 0 < 1-x := by linarith
  have b : 0 < (1-x)^2 := by positivity
  have c : 0 < (1-x)^2+x := by linarith
  have e : 0 < 1-q := by linarith
  have d : x / ((1-x)^2+x) < 1 := (div_lt_one c).mpr (by linarith)
  have g := sub_pos.mpr d
  refine ⟨div_nonneg hx c.le, d, ?_, ?_⟩
  · field_simp
  · unfold boundaryPrice
    field_simp

omit [IsProbabilityMeasure P] in
/-- Marked components with a leg at time zero are charged to a site
    in A. Other nontrivial marks are charged to one boundary crossing.
    The marked maps and the swap identity are external inputs. -/
theorem swap_moment (D : Marks s (fun c => 2*v c) ξ Z)
    (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hx' : x < 1)
    (nonneg : ∀ c ∈ s, 0 ≤ v c)
    (initial : C → Prop) [DecidablePred initial]
    (src : C → ℕ) (edge : C → E) (layer : C → ℕ) (M : ℕ)
    (hit : ∀ c ∈ s.filter initial, src c ∈ A)
    (timed : ∀ i ∈ A, Rooted H ((s.filter initial).filter (fun c => src c = i)) v T)
    (cross : ∀ c ∈ s.filter (fun c => ¬initial c), edge c ∈ cut)
    (when : ∀ c ∈ s.filter (fun c => ¬initial c), layer c < M)
    (restart : ∀ e ∈ cut, ∀ k ∈ range M, Rooted H
      (((s.filter (fun c => ¬initial c)).filter (fun c => edge c = e)).filter
        (fun c => layer c = k)) v ((2/q*(x/(1-x)))*q^(k+1)))
    (swapped : (∫ ω, exp (S ω) ∂P) ≤ ∫ ω, Z ω ∂ξ) :
    (∫ ω, exp (S ω) ∂P) ≤ exp (2*cut.card*boundaryPrice q x + 2*A.card*T) := by
  have one := sum_per_source A src hit (fun i hi => (timed i hi).bound)
  have two := boundary_bound hq hq' hx hx' cut M edge layer cross when restart
  apply swapped.trans
  apply D.estimate (fun c hc => mul_nonneg (by norm_num) (nonneg c hc))
  rw [← mul_sum, ← sum_filter_add_sum_filter_not s initial v]
  linarith

theorem swap_mean {C : ℝ} (fin : Integrable S P) (expo : Integrable (fun ω => exp (S ω)) P)
    (moment : (∫ ω, exp (S ω) ∂P) ≤ exp C) :
    (∫ ω, S ω ∂P) ≤ C := by
  have lg : Integrable (fun ω => log (exp (S ω))) P := by simpa
  simpa using mean_log_le (exp_pos C)
    (Filter.Eventually.of_forall fun ω => exp_pos (S ω)) expo lg moment

end Monitoring
