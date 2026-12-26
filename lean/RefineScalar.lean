import RefineIntegral

/-! # Scalar averages preserve joint quadratic bounds, with no ordering of the endpoints. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*}
variable {b c : ℝ → ℝ}

theorem avg_symm (b : ℝ → ℝ) (u v : ℝ) : avg b v u = avg b u v := by
  rw [avg,avg,intervalIntegral.integral_symm u v,← neg_sub v u,inv_neg,neg_mul_neg]

theorem avg_const (a : ℝ) {u v : ℝ} (hne : u ≠ v) : avg (fun _ => a) u v = a := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul,inv_mul_cancel_left₀
    (sub_ne_zero.mpr (Ne.symm hne))]

theorem avg_nonneg (h : ∀ t, 0 ≤ b t) (u v : ℝ) : 0 ≤ avg b u v := by
  have aux {a d : ℝ} (hle : a ≤ d) : 0 ≤ avg b a d :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hle))
      (intervalIntegral.integral_nonneg_of_forall hle h)
  rcases le_total u v with huv|hvu
  · exact aux huv
  rw [avg_symm]
  exact aux hvu

theorem avg_mono (hi : ∀ u v, IntervalIntegrable b volume u v)
    (hj : ∀ u v, IntervalIntegrable c volume u v) (hle : ∀ t, b t ≤ c t) (u v : ℝ) :
    avg b u v ≤ avg c u v := by
  have h := avg_nonneg (b:=fun t => c t - b t) (fun t => sub_nonneg.mpr (hle t)) u v
  rw [avg,intervalIntegral.integral_sub (hj u v) (hi u v),mul_sub] at h
  exact sub_nonneg.mp h

theorem avg_sum {z : I → ℝ → ℝ} (s : Finset I)
    (hi : ∀ i ∈ s, ∀ u v, IntervalIntegrable (z i) volume u v) (u v : ℝ) :
    avg (fun t => ∑ i ∈ s, z i t) u v = ∑ i ∈ s, avg (z i) u v := by
  simp only [avg]
  rw [intervalIntegral.integral_finset_sum (fun i h => hi i h u v),Finset.mul_sum]

theorem avg_sub (hi : ∀ u v, IntervalIntegrable b volume u v)
    (hj : ∀ u v, IntervalIntegrable c volume u v) (u v : ℝ) :
    avg (fun t => b t - c t) u v = avg b u v - avg c u v := by
  simp only [avg,intervalIntegral.integral_sub (hi u v) (hj u v),mul_sub]

theorem avg_mul_const (b : ℝ → ℝ) (u v a : ℝ) :
    avg (fun t => b t * a) u v = avg b u v * a := by
  rw [avg,avg,intervalIntegral.integral_mul_const,mul_assoc]

theorem avg_const_mul (b : ℝ → ℝ) (u v a : ℝ) :
    avg (fun t => a * b t) u v = a * avg b u v := by
  rw [avg,avg,intervalIntegral.integral_const_mul,mul_left_comm]

theorem avg_sq (hbi : ∀ u v, IntervalIntegrable b volume u v)
    (h2i : ∀ u v, IntervalIntegrable (fun t => b t ^ 2) volume u v) (u v : ℝ) :
    avg b u v ^ 2 ≤ avg (fun t => b t ^ 2) u v := by
  by_cases h : u = v
  · subst v; simp [avg]
  let a := avg b u v
  have h1 (x y : ℝ) : IntervalIntegrable (fun t => 2*a*b t) volume x y :=
    (hbi x y).const_mul _
  have h0 (x y : ℝ) : IntervalIntegrable (fun _ => a^2) volume x y := intervalIntegrable_const
  have ht := avg_mono (b:=fun t => 2*a*b t - a^2)
    (fun x y => (h1 x y).sub (h0 x y)) h2i
    (fun t => by change 2*a*b t - a^2 ≤ b t^2; nlinarith only [sq_nonneg (a-b t)]) u v
  rw [avg_sub h1 h0,avg_const_mul,avg_const _ h] at ht
  simpa only [show 2*a*avg b u v - a^2 = avg b u v^2 from by unfold a; ring] using ht

theorem cavg_le_avg (hi : ∀ u v, IntervalIntegrable b volume u v)
    (h : ∀ t, ‖f t‖ ≤ b t) (u v : ℝ) : ‖cavg f u v‖ ≤ avg b u v := by
  have hp := avg_nonneg (b:=b) (fun t => (norm_nonneg _).trans (h t)) u v
  rw [← abs_of_nonneg hp,cavg,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    avg,abs_mul,abs_inv]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le
    (Eventually.of_forall h) (hi u v)) (by positivity)


end Monitoring.Refine
