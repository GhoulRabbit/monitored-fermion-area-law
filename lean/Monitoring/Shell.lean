import Monitoring.GraphCount
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities

open Finset
noncomputable section
namespace Monitoring

/-- d is u^(-distance), or zero if the complement is unreachable. -/
def shell (δ d : ℝ) := if δ < 1 then d ^ (δ/(1-δ)) else 0

variable {d a T δ : ℝ}

lemma shell_trade (h : 0 < δ) (h' : δ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (ha : 0 ≤ a) :
    (d*a)^δ ≤ δ*a + (1-δ)*shell δ d := by
  rcases h'.eq_or_lt with he | ht
  · rw [he, Real.rpow_one, sub_self, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right hd' ha
  have hb := sub_pos.mpr ht
  rw [Real.mul_rpow hd ha, mul_comm (d^δ), shell, if_pos ht]
  have gm := Real.geom_mean_le_arith_mean2_weighted h.le hb.le ha
    (Real.rpow_nonneg hd (δ/(1-δ))) (by ring)
  rw [← Real.rpow_mul hd, div_mul_cancel₀ _ hb.ne'] at gm
  exact gm

theorem row_shell (h : 0 < δ) (h' : δ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (ht : 0 ≤ T) :
    (d*a + T)^δ ≤ δ*a + (1-δ)*shell δ d + T^δ :=
  (Real.rpow_add_le_add_rpow (mul_nonneg hd ha) ht h.le h').trans
    (add_le_add (shell_trade h h' hd hd' ha) le_rfl)

def graphBound (A : Finset ℕ) (δ T B : ℝ) (d : ℕ → ℝ) :=
  δ*B + (1-δ)*(∑ i ∈ A, shell δ (d i)) + A.card*T^δ

theorem sum_shell {A : Finset ℕ} {d f : ℕ → ℝ} {B : ℝ}
    (h : 0 < δ) (h' : δ ≤ 1) (ht : 0 ≤ T)
    (discount : ∀ i ∈ A, 0 ≤ d i ∧ d i ≤ 1) (pos : ∀ i ∈ A, 0 ≤ f i)
    (total : ∑ i ∈ A, f i ≤ B) :
    ∑ i ∈ A, (d i*f i+T)^δ ≤ graphBound A δ T B d := by
  apply (sum_le_sum fun i hi =>
    row_shell h h' (discount i hi).1 (discount i hi).2 (pos i hi) ht).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, nsmul_eq_mul, graphBound]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left total h.le) le_rfl) le_rfl

@[simp] theorem graph_one (A : Finset ℕ) (d : ℕ → ℝ) (T B : ℝ) :
    graphBound A 1 T B d = B + A.card*T := by simp [graphBound]
end Monitoring
