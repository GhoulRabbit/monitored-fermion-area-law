import BondMultiPrepend
import BondMultiEulerPhysical
import TwistRate

/-! The transient in physical time. A single constant covers times shorter than
one full layer, without charging a fictitious crossing at the initial surface. -/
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

def perimeter (m n : ℕ) (ends : I → Occ (m+n)) : ℝ :=
  (boundaryEdges ends (Row.paint m n)).card

def spatialCost (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) (β : ℝ) :=
  Monitoring.coefficient β *
    (exponent β * (perimeter m n ends * (1449/100)) +
      (1-exponent β) * ∑ i ∈ range m, shell (exponent β) (signedDiscount^Row.depth m n ends B i))

def elapsedCost (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) (β a t : ℝ) :=
  spatialCost m n ends B β + timeConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t)

def discreteCost (m n : ℕ) (ends : I → Occ (m+n)) (B M : ℕ) (β : ℝ) :=
  Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^M)
    (perimeter m n ends * (1449/100)) (fun i => signedDiscount^Row.depth m n ends B i) +
    ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * exp (-(M:ℝ)*signedScale/6)^β

omit [NeZero (m+n)] [DecidableEq I] in
theorem spatialCost_nn (B : ℕ) {β : ℝ} (hb : 0 < β) :
    0 ≤ spatialCost m n ends B β := by
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  obtain ⟨he,hu⟩ := exponent_mem hb
  refine mul_nonneg (coefficient_pos hb).le (add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hu) ?_))
  · unfold perimeter
    positivity
  apply sum_nonneg
  intro i _
  unfold shell
  split <;> positivity

omit [NeZero (m+n)] [DecidableEq I] in
theorem elapsed_cost (B : ℕ) {M : ℕ} {β : ℝ} (hb : 0 < β) (hu : β ≤ 1/2)
    (ht : 2*a*t ≤ (M:ℝ)+1) :
    discreteCost m n ends B M β ≤ elapsedCost m n ends B β a t := by
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  let y := exp (signedScale*β/6)*exp (-scaleDecay β a*t)
  have he := elapsed hb ht
  have hc := coefficient_pos hb
  have hp := prefactor_pos hb
  have hmn : (m:ℝ) ≤ ((m+n:ℕ):ℝ) := by simp
  simp only [discreteCost,graphBound,card_range,mul_add (Monitoring.coefficient β),← add_assoc]
  let v := ((m+n:ℕ):ℝ)
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul hmn ((slab_discount hb hu M).trans he) (by positivity) (by positivity)) hc.le
  have h2 := mul_le_mul_of_nonneg_left he
      (show 0 ≤ ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) by positivity)
  unfold elapsedCost spatialCost timeConstant
  linarith only [h1,h2]

omit [NeZero (m+n)] [DecidableEq I] in
theorem short_cost (B : ℕ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1/2) (ht : 2*a*t ≤ 1) :
    Real.log (Fintype.card (Occ m)) / (1-β) ≤ elapsedCost m n ends B β a t := by
  have he := elapsed (M:=0) hb (a:=a) (t:=t) (by simpa using ht)
  simp only [Nat.cast_zero,neg_zero,zero_mul,zero_div,Real.exp_zero,Real.one_rpow] at he
  have hc := coefficient_pos hb
  have hp := prefactor_pos hb
  have h8 : 2 ≤ Monitoring.coefficient β + (9:ℝ)^β * prefactor β + 8 := by
    have hv : 0 ≤ (9:ℝ)^β * prefactor β := by positivity
    linarith
  have hl : Real.log (Fintype.card (Occ m)) ≤ (m:ℝ) := by
    simp only [Occ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hh : 0 < 1-β := by linarith
  have hmn : (m:ℝ) ≤ ((m+n:ℕ):ℝ) := by simp
  calc
    _ ≤ 2 * (m:ℝ) := by
      rw [div_le_iff₀ hh]
      nlinarith only [hl,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    _ ≤ (Monitoring.coefficient β + (9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) *
        (exp (signedScale*β/6)*exp (-scaleDecay β a*t)) :=
      le_trans (mul_le_mul h8 hmn (by positivity) (by positivity))
        (le_mul_of_one_le_right (by positivity) he)
    _ ≤ _ := by
      unfold elapsedCost timeConstant
      have hn := spatialCost_nn (m:=m) (n:=n) (ends:=ends) B hb
      linarith

end Monitoring.Bond
