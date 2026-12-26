import RefineIntegralBase

/-! # Joint measurability and scalar bounds for interval averages -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*} [Fintype I]

theorem cavg_measurable (hi : ∀ u v, IntervalIntegrable f volume u v) :
    Measurable (fun p : ℝ × ℝ => cavg f p.1 p.2) := by
  have he (u v : ℝ) : (∫ t in u..v, f t) = (∫ t in (0:ℝ)..v, f t) -
      ∫ t in (0:ℝ)..u, f t :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)))
  have hc := (intervalIntegral.continuous_primitive hi 0).measurable
  conv => arg 1; ext p; rw [cavg,he]
  exact ((Complex.continuous_ofReal.measurable.comp
    (measurable_snd.sub measurable_fst)).inv).mul
    ((hc.comp measurable_snd).sub (hc.comp measurable_fst))

theorem mean_measurable (hi : locInt F) (i j : Occ k) :
    Measurable (fun p : ℝ × ℝ => mean F p.1 p.2 i j) := cavg_measurable (hi i j)

theorem avg_measurable {g : ℝ → ℝ} (hi : ∀ u v, IntervalIntegrable g volume u v) :
    Measurable (fun p : ℝ × ℝ => avg g p.1 p.2) := by
  have he (u v : ℝ) : (∫ t in u..v, g t) = (∫ t in (0:ℝ)..v, g t) -
      ∫ t in (0:ℝ)..u, g t :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)))
  have hc := (intervalIntegral.continuous_primitive hi 0).measurable
  conv => arg 1; ext p; rw [avg,he]
  exact ((measurable_snd.sub measurable_fst).inv).mul
    ((hc.comp measurable_snd).sub (hc.comp measurable_fst))

theorem interval_bounded {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hm : AEStronglyMeasurable f volume) (hb : ∀ t, ‖f t‖ ≤ B) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff]
  apply ((integrableOn_const (C:=B)).mpr (Or.inr measure_Ioc_lt_top)).mono'
    hm.restrict
  exact Eventually.of_forall fun t => hb t

theorem cavg_bound (hb : ∀ t, ‖f t‖ ≤ B) (u v : ℝ) : ‖cavg f u v‖ ≤ B := by
  have hp := (norm_nonneg _).trans (hb 0)
  by_cases h : v=u
  · subst v
    simpa [cavg] using hp
  have hn : |v-u| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
  rw [cavg,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t))
    (by positivity : 0 ≤ |v-u|⁻¹)).trans_eq ?_
  rw [mul_comm B,inv_mul_cancel_left₀ hn]

theorem avg_bound {g : ℝ → ℝ} (hb : ∀ t, |g t| ≤ B) (u v : ℝ) : |avg g u v| ≤ B := by
  have h : ∀ t, ‖(g t:ℂ)‖ ≤ B := by simpa using hb
  simpa only [cavg_ofReal,Complex.norm_real,Real.norm_eq_abs] using cavg_bound h u v

theorem avg_additive {g : ℝ → ℝ} (hi : ∀ u v, IntervalIntegrable g volume u v)
    (u v w : ℝ) :
    (w-u)*avg g u w = (v-u)*avg g u v + (w-v)*avg g v w := by
  have he (a b : ℝ) : (b-a)*avg g a b = ∫ t in a..b, g t := by
    by_cases h : b=a
    · subst b; simp
    rw [avg,mul_inv_cancel_left₀ (sub_ne_zero.mpr h)]
  rw [he,he,he,intervalIntegral.integral_add_adjacent_intervals (hi u v) (hi v w)]

end Monitoring.Refine
