import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt

/-! Energy estimates for a comparison on a nonuniform time grid.
The drift is measured per unit time.  The innovation is the full
increment.  Its mixed term with the predictable part vanishes in L².
Allow a contraction after each comparison, including at zero-time jumps.
-/
noncomputable section
namespace Monitoring.TimeGrid
open Finset Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem drift_sq (x y : H) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    ‖x + h • y‖ ^ 2 ≤ (1 + h) * ‖x‖ ^ 2 + 2 * h * ‖y‖ ^ 2 := by
  have hy : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hv := sq_nonneg ‖x - y‖
    rw [norm_sub_sq_real] at hv
    linarith
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hh) (sq_nonneg ‖y‖)
  nlinarith only [mul_le_mul_of_nonneg_left hy hh,h2]

def comparison (x y : H) (h c r : ℝ) : Prop :=
  ∃ d z : H, ‖y‖ ≤ ‖x + h • d + z‖ ∧ ⟪x + h • d, z⟫ = 0 ∧
    h * ‖d‖ ^ 2 + ‖z‖ ^ 2 ≤ c * (h * ‖x‖ ^ 2 + h ^ 2) + r

theorem comparison.bound {x y : H} {h c r : ℝ}
    (a : comparison x y h c r) (hh : 0 ≤ h) (h1 : h ≤ 1) :
    ‖y‖ ^ 2 ≤ (1 + (1 + 2 * c) * h) * ‖x‖ ^ 2 + 2 * (c * h ^ 2 + r) := by
  obtain ⟨d,z,hd,hz,ha⟩ := a
  have hu := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [norm_add_sq_real,hz] at hu
  nlinarith only [hu,drift_sq x d hh h1,ha,sq_nonneg ‖z‖]

theorem jumping {x y : H} (c : ℝ) (h : ‖y‖ ≤ ‖x‖) :
    comparison x y 0 c 0 := by
  exact ⟨0,0,by simpa using h,by simp,by simp⟩

theorem gronwall {e h r : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (he : e 0 = 0)
    (n : ℕ) (hh : ∀ j < n, 0 ≤ h j) (hr : ∀ j < n, 0 ≤ r j)
    (hs : ∀ j < n, e (j+1) ≤ (1 + c * h j) * e j + r j) :
    e n ≤ Real.exp (c * ∑ i ∈ range n, h i) * ∑ i ∈ range n, r i := by
  induction n with
  | zero => simp [he]
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have hh' (j : ℕ) (hj : j < n) := hh j (lt_trans hj hn)
    have hr' (j : ℕ) (hj : j < n) := hr j (lt_trans hj hn)
    have hi := ih hh' hr' (fun j hj => hs j (lt_trans hj hn))
    have hs0 : 0 ≤ ∑ i ∈ range n, h i :=
      sum_nonneg fun i hi => hh' i (mem_range.mp hi)
    have hr0 : 0 ≤ ∑ i ∈ range n, r i :=
      sum_nonneg fun i hi => hr' i (mem_range.mp hi)
    let A := Real.exp (c * ∑ i ∈ range n, h i)
    let B := Real.exp (c * h n)
    have hp : 0 ≤ 1 + c * h n := add_nonneg zero_le_one (mul_nonneg hc (hh n hn))
    have hb : 1 + c * h n ≤ B := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hk : 1 ≤ A * B :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hc hs0))
        (Real.one_le_exp (mul_nonneg hc (hh n hn)))
    rw [sum_range_succ,sum_range_succ,mul_add c,Real.exp_add]
    calc
      e (n+1) ≤ (1 + c * h n) * e n + r n := hs n hn
      _ ≤ B * (A * ∑ i ∈ range n, r i) + (A * B) * r n :=
        add_le_add (mul_le_mul_of_nonneg_left hi hp |>.trans
          (mul_le_mul_of_nonneg_right hb (mul_nonneg (Real.exp_nonneg _) hr0)))
          (le_mul_of_one_le_left (hr n hn) hk)
      _ = A * B * ((∑ i ∈ range n, r i) + r n) := by ring

/-- A grid starts at zero and ends at the specified difference.
The extra local terms allow an accumulated consistency error R. -/
def reaches (u : H) (c T δ R : ℝ) : Prop :=
  ∃ (n : ℕ) (h r : ℕ → ℝ) (x : ℕ → H),
    x 0 = 0 ∧ x n = u ∧ (∑ i ∈ range n, h i) ≤ T ∧ (∑ i ∈ range n, r i) ≤ R ∧
    (∀ j < n, 0 ≤ h j ∧ h j ≤ 1 ∧ h j ≤ δ ∧ 0 ≤ r j) ∧
    ∀ j < n, comparison (x j) (x (j+1)) (h j) c (r j)

theorem reaches.bound {u : H} {c T δ R : ℝ} (a : reaches u c T δ R)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) :
    ‖u‖ ^ 2 ≤ Real.exp ((1 + 2*c)*T) * (2 * (c * (δ*T) + R)) := by
  obtain ⟨n,h,r,x,h0,hu,hT,hR,hb,hs⟩ := a
  have hh (j : ℕ) (hj : j < n) := (hb j hj).1
  have hr (j : ℕ) (hj : j < n) := (hb j hj).2.2.2
  have hr' (j : ℕ) (hj : j < n) : 0 ≤ 2 * (c * (h j)^2 + r j) := by
    have := hr j hj
    positivity
  have hsq : ∑ j ∈ range n, h j ^ 2 ≤ δ*T := by
    calc
      _ ≤ ∑ j ∈ range n, δ * h j := by
        apply sum_le_sum
        intro j hj
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hb j (mem_range.mp hj)).2.2.1 (hh j (mem_range.mp hj))
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hT hd
  have hcost : ∑ j ∈ range n, 2 * (c * h j ^ 2 + r j) ≤ 2 * (c * (δ*T) + R) := by
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq hc) hR)
      (by norm_num)
  have hC : 0 ≤ 1 + 2*c := by positivity
  rw [← hu]
  exact (gronwall (e := fun j => ‖x j‖ ^ 2) (h := h)
    (r := fun j => 2 * (c * h j ^ 2 + r j)) hC (by simp [h0]) n hh hr'
    (fun j hj => (hs j hj).bound (hh j hj) (hb j hj).2.1)).trans
    (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hC)) hcost
      (sum_nonneg fun i hi => hr' i (mem_range.mp hi)) (Real.exp_nonneg _))

theorem reaches.limit {u : ℕ → H} {c T : ℝ} {δ R : ℕ → ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, 0 ≤ δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ i, reaches (u i) c T (δ i) (R i)) :
    Tendsto (fun i => ‖u i‖) atTop (𝓝 0) := by
  have hbound : Tendsto (fun i => Real.exp ((1 + 2*c)*T) * (2 * (c * (δ i*T) + R i)))
      atTop (𝓝 0) := by
    simpa using ((((hδ.mul_const T).const_mul c).add hR).const_mul 2).const_mul
      (Real.exp ((1 + 2*c)*T))
  have hsq : Tendsto (fun i => ‖u i‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun i => sq_nonneg _) (fun i => (ha i).bound hc (hd i))
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

end Monitoring.TimeGrid
