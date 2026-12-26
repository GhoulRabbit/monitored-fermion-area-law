import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Integration of the clipped scalar singular values. -/
noncomputable section
namespace Monitoring.Clip
open Set MeasureTheory Real

def density (b x t : ℝ) : ℝ := min x t * t ^ (b - 2)

theorem scalar_integral {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 ≤ x) :
    IntegrableOn (density b x) (Ioi 0) ∧
      b * (1-b) * (∫ t in Ioi 0, density b x t) = x ^ b := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have eq : EqOn (density b 0) (fun _ => 0) (Ioi 0) := by
      intro t ht
      simp [density,min_eq_left (le_of_lt (mem_Ioi.mp ht))]
    refine ⟨(integrableOn_zero).congr_fun eq.symm measurableSet_Ioi,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi eq]
    simp [Real.zero_rpow hb.ne']
  have hl : -1 < b - 1 := by linarith
  have hr : b - 2 < -1 := by linarith
  have el : EqOn (density b x) (fun t => t ^ (b-1)) (Ioc 0 x) := by
    intro t ht
    change min x t * t ^ (b - 2) = t ^ (b - 1)
    rw [min_eq_right ht.2, mul_comm,← Real.rpow_add_one (ne_of_gt ht.1)]
    ring_nf
  have er : EqOn (density b x) (fun t => x * t ^ (b-2)) (Ioi x) := by
    intro t ht
    simp only [density,min_eq_left (le_of_lt (mem_Ioi.mp ht))]
  have fi : IntegrableOn (fun t : ℝ => t ^ (b-1)) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hl)
  have fj : IntegrableOn (fun t : ℝ => x * t ^ (b-2)) (Ioi x) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hr h) x
  have il := fi.congr_fun el.symm measurableSet_Ioc
  have ir := fj.congr_fun er.symm measurableSet_Ioi
  have hd : Disjoint (Ioc 0 x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ hy hz => not_lt.mpr hy.2 hz
  rw [← Ioc_union_Ioi_eq_Ioi h.le]
  refine ⟨il.union ir,?_⟩
  rw [setIntegral_union hd measurableSet_Ioi il ir,
    setIntegral_congr_fun measurableSet_Ioc el,setIntegral_congr_fun measurableSet_Ioi er,
    ← intervalIntegral.integral_of_le h.le,integral_rpow (Or.inl hl),integral_const_mul,
    integral_Ioi_rpow_of_lt hr h,sub_add_cancel,Real.zero_rpow hb.ne',sub_zero,
    show b-2+1 = b-1 by ring]
  have hm : x ^ (b-1) * x = x ^ b := by
    rw [← Real.rpow_add_one h.ne',sub_add_cancel]
  have hz : b-1 ≠ 0 := ne_of_lt (by linarith)
  rw [← hm]
  field_simp
  ring

variable {D : Type*} [Fintype D] {b : ℝ}

theorem sum_integral (hb : 0 < b) (hu : b < 1) (x : D → ℝ) (hx : ∀ i, 0 ≤ x i) :
    IntegrableOn (fun t => (∑ i, min (x i) t) * t ^ (b - 2)) (Ioi 0) ∧
    b * (1-b) * (∫ t in Ioi 0, (∑ i, min (x i) t) * t ^ (b-2)) = ∑ i, (x i) ^ b := by
  have hi (i : D) (_ : i ∈ Finset.univ) :
      Integrable (density b (x i)) (volume.restrict (Ioi 0)) :=
    (scalar_integral hb hu (hx i)).1
  have eq : (fun t : ℝ => (∑ i, min (x i) t) * t ^ (b-2)) =
      fun t => ∑ i, density b (x i) t := by
    funext t
    rw [Finset.sum_mul]
    rfl
  rw [eq]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (scalar_integral hb hu (hx i)).2

theorem powers_of_caps (hb : 0 < b) (hu : b < 1)
    {x y z : D → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ t : ℝ, 0 < t →
      ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) :
    ∑ i, (x i) ^ b ≤ (∑ i, (y i) ^ b) + ∑ i, (z i) ^ b := by
  obtain ⟨fx,ex⟩ := sum_integral hb hu x hx
  obtain ⟨fy,ey⟩ := sum_integral hb hu y hy
  obtain ⟨fz,ez⟩ := sum_integral hb hu z hz
  rw [← ex,← ey,← ez,← mul_add,← integral_add fy fz]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on fx
    (Integrable.add fy fz) measurableSet_Ioi ?_) (mul_nonneg hb.le (sub_nonneg.mpr hu.le))
  intro t ht
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hs t ht) (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp ht)) _)

end Monitoring.Clip
