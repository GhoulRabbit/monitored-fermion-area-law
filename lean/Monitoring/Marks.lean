import Monitoring.Rooted
import Monitoring.Records
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Real MeasureTheory
noncomputable section
namespace Monitoring

variable {C ι Ω : Type*} {s : Finset C} {w : C → ℝ}
  {P : Finset (Finset C)} {K : ℝ}

theorem sum_marked (nonneg : ∀ c ∈ s, 0 ≤ w c)
    (compat : P ⊆ s.powerset) (bd : (∑ c ∈ s, w c) ≤ K) :
    (∑ f ∈ P, ∏ c ∈ f, w c) ≤ exp K := by
  calc
    _ ≤ ∑ f ∈ s.powerset, ∏ c ∈ f, w c :=
      sum_le_sum_of_subset_of_nonneg compat fun f hf _ =>
        prod_nonneg fun c hc => nonneg c (mem_powerset.mp hf hc)
    _ = ∏ c ∈ s, (1+w c) := by rw [prod_one_add]
    _ ≤ ∏ c ∈ s, exp (w c) := prod_le_prod
      (fun c hc => add_nonneg zero_le_one (nonneg c hc))
      (fun c _ => by linarith [Real.add_one_le_exp (w c)])
    _ ≤ exp K := by rw [← Real.exp_sum]; exact exp_le_exp.mpr bd

variable [MeasurableSpace Ω] {ξ : Measure Ω} {T : Ω → ℝ}

/-- From the marked expansion of a single two-copy vector to an
    integrated bound. The marked maps are estimated jointly for each
    compatible family before the incompatibility restriction is dropped. -/
structure Marks (s : Finset C) (w : C → ℝ) (ξ : Measure Ω) (T : Ω → ℝ) where
  families : Finset (Finset C)
  compat : families ⊆ s.powerset
  bound : Finset C → Ω → ℝ
  decomp : ∀ᵐ ω ∂ξ, T ω ≤ ∑ f ∈ families, bound f ω
  fin : Integrable T ξ
  each : ∀ f ∈ families, Integrable (bound f) ξ
  price : ∀ f ∈ families, (∫ ω, bound f ω ∂ξ) ≤ ∏ c ∈ f, w c

theorem Marks.estimate (D : Marks s w ξ T)
    (nonneg : ∀ c ∈ s, 0 ≤ w c) (bd : (∑ c ∈ s, w c) ≤ K) :
    (∫ ω, T ω ∂ξ) ≤ exp K := by
  calc
    _ ≤ ∫ ω, ∑ f ∈ D.families, D.bound f ω ∂ξ :=
      integral_mono_ae D.fin (integrable_finset_sum _ D.each) D.decomp
    _ = ∑ f ∈ D.families, ∫ ω, D.bound f ω ∂ξ := integral_finset_sum _ D.each
    _ ≤ ∑ f ∈ D.families, ∏ c ∈ f, w c := sum_le_sum D.price
    _ ≤ _ := sum_marked nonneg D.compat bd

theorem sum_per_source [DecidableEq ι] (t : Finset ι) (src : C → ι)
    (hit : ∀ c ∈ s, src c ∈ t)
    (bd : ∀ i ∈ t, (∑ c ∈ s with src c = i, w c) ≤ K) :
    ∑ c ∈ s, w c ≤ t.card * K := by
  rw [← sum_fiberwise_of_maps_to hit w]
  exact (sum_le_sum bd).trans_eq (by rw [sum_const, nsmul_eq_mul])

end Monitoring
