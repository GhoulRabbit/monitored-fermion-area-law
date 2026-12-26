import BondMultiTimed
import BondMultiChain

/-! A geometric majorant for all orders and all subsets of an open chain.
The distance cap is the actual number of complete slabs. Its residual is
absorbed by the transient, even when no path reaches the opposite side. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

variable {β : ℝ} {M : ℕ} {f : Fin (m+n) → Fin (m+n)}

def chainRatio (β : ℝ) :=
  if exponent β < 1 then signedDiscount^(exponent β / (1-exponent β)) else 0

def areaConstant (β : ℝ) :=
  Monitoring.coefficient β * (exponent β * (1449/100) +
    (1-exponent β) * (4*(chainRatio β / (1-chainRatio β))))

def memoryConstant (β : ℝ) :=
  timeConstant β + Monitoring.coefficient β * (1-exponent β) * exp (signedScale*β/6)

theorem ratio_le (hb : 0 < β) : 0 ≤ chainRatio β ∧
    chainRatio β ≤ signedDiscount^exponent β ∧ chainRatio β < 1 := by
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  have hz' : signedDiscount < 1 := by norm_num [signedDiscount]
  obtain ⟨he,hu⟩ := exponent_mem hb
  have hs : chainRatio β ≤ signedDiscount^exponent β := by
    unfold chainRatio
    split
    next h =>
      apply Real.rpow_le_rpow_of_exponent_ge hz hz'.le
      rw [le_div_iff₀ (sub_pos.mpr h)]
      nlinarith
    exact Real.rpow_nonneg hz.le _
  refine ⟨?_,hs,hs.trans_lt (Real.rpow_lt_one hz.le hz' he)⟩
  unfold chainRatio
  split <;> positivity

theorem chain_constants_pos (hb : 0 < β) :
    0 < areaConstant β ∧ 0 < memoryConstant β := by
  have he := exponent_mem hb
  have hr := ratio_le hb
  have h1 := div_nonneg hr.1 (sub_nonneg.mpr hr.2.2.le)
  have h2 := sub_nonneg.mpr he.2
  exact ⟨mul_pos (coefficient_pos hb) (add_pos_of_pos_of_nonneg (mul_pos he.1 (by norm_num))
    (mul_nonneg h2 (by positivity))),add_pos_of_pos_of_nonneg (constants_pos hb).2
      (mul_nonneg (mul_nonneg (coefficient_pos hb).le h2) (exp_pos _).le)⟩

theorem shell_le_ratio (hb : 0 < β) (j : ℕ) :
    shell (exponent β) (signedDiscount^j) ≤ chainRatio β ^ j := by
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  by_cases h : exponent β < 1
  · rw [shell,if_pos h,chainRatio,if_pos h,← Real.rpow_natCast_mul hz.le,
      ← Real.rpow_mul_natCast hz.le,mul_comm]
  rw [shell,if_neg h]
  exact pow_nonneg (ratio_le hb).1 _

omit [DecidableEq I] [NeZero (m+n)] in
theorem elapsed_chain (h2 : ∀ e, (ends e).card ≤ 2) (hf : Function.Injective f)
    (hn : Nearest ends (fun i => (f i).val)) (hb : 0 < β) (hu : β ≤ 1/2)
    (ht : 2*a*t ≤ (M:ℝ)+1) :
    elapsedCost m n ends M β a t ≤ areaConstant β * perimeter m n ends +
      memoryConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t) := by
  have hr := ratio_le hb
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  have hx := (sum_le_sum (s:=range m) fun i _ =>
    shell_le_ratio hb (Row.depth m n ends M i)).trans (Row.chain_discount M h2 hf hn hr.1 hr.2.2)
  have hy : chainRatio β ^ M ≤ exp (signedScale*β/6)*exp (-scaleDecay β a*t) := by
    refine (pow_le_pow_left₀ hr.1 hr.2.1 M).trans ?_
    rw [← Real.rpow_mul_natCast hz.le,mul_comm,Real.rpow_natCast_mul hz.le]
    exact (slab_discount hb hu M).trans (elapsed hb ht)
  have hmn : (m:ℝ) ≤ ((m+n:ℕ):ℝ) := by simp
  have hxy := hx.trans (add_le_add (mul_le_mul hmn hy (pow_nonneg hr.1 _) (by positivity)) le_rfl)
  have hh := mul_le_mul_of_nonneg_left hxy
    (mul_nonneg (coefficient_pos hb).le (sub_nonneg.mpr (exponent_mem hb).2))
  unfold elapsedCost spatialCost areaConstant memoryConstant perimeter
  linarith only [hh]

end Monitoring.Bond
