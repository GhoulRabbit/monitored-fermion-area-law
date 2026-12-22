import Monitoring.JWFlip
import Mathlib.Data.Complex.Trigonometric

/-! Real two-copy gates on an arbitrary list of sites. -/
noncomputable section
namespace Monitoring
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def hyperbolicGate (t : ℝ) (j : Fin k) (X : Twin k J) : Twin k J :=
  (Real.cosh (2*t) : ℂ) • X + (Real.sinh (2*t) : ℂ) • pairFlip j X

def boostSite (t : ℝ) (j : Fin k) (X : Twin k J) : Twin k J :=
  Matrix.of fun a b => if j ∈ a.1 ∆ b.1 then hyperbolicGate t j X a b else X a b

theorem boost_odd (t : ℝ) {j : Fin k} {X : Twin k J} (h : oddAt j X) :
    boostSite t j X = hyperbolicGate t j X := by
  ext a b
  simp only [boostSite,of_apply]
  split
  · rfl
  next hn =>
    have h₁ := not_not.mp (mt (h a b) hn)
    have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hn))
    simp [hyperbolicGate,pairFlip,h₁,h₂]

theorem boost_even (t : ℝ) {j : Fin k} {X : Twin k J} (h : evenAt j X) :
    boostSite t j X = X := by
  ext a b
  simp only [boostSite,of_apply]
  split
  next hp =>
    have h₁ := not_not.mp (mt (h a b) (not_not.mpr hp))
    have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using not_not.mpr hp))
    simp [hyperbolicGate,pairFlip,h₁,h₂]
  · rfl

theorem boost_prescribed (t : ℝ) (j : Fin k) {s : Occ k} {X : Twin k J}
    (h : prescribed s X) : prescribed s (boostSite t j X) := by
  intro a b hn
  have hf := h (flipCopy {j} a) (flipCopy {j} b)
    (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hn)
  simp [boostSite,hyperbolicGate,pairFlip,h a b hn,hf]

def boost (t : ℝ) : List (Fin k) → Twin k J → Twin k J
  | [], X => X
  | j :: l, X => boostSite t j (boost t l X)

theorem boost_label (t : ℝ) (l : List (Fin k)) {s : Occ k} {X : Twin k J}
    (h : prescribed s X) : prescribed s (boost t l X) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact boost_prescribed _ _ ih

theorem hyperbolic_weight (t : ℝ) :
    Real.cosh t + |Real.sinh t| = Real.exp |t| := by
  have h (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Real.sinh a := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (h t ht),abs_of_nonneg ht,Real.cosh_add_sinh]
  · rw [abs_of_nonpos ht,← Real.cosh_add_sinh,Real.cosh_neg,Real.sinh_neg]
    have g := h (-t) (neg_nonneg.mpr ht)
    rw [Real.sinh_neg] at g
    rw [abs_of_nonpos (neg_nonneg.mp g)]

variable [Fintype J] [DecidableEq J]

theorem hyperbolic_bound (t : ℝ) (j : Fin k) (X : Twin k J) :
    schmidtSum (hyperbolicGate t j X) ≤ Real.exp (2*|t|) * schmidtSum X := by
  apply le_trans (schmidt_add _ _)
  rw [schmidt_smul_nn _ (Real.cosh_pos _).le,schmidt_smul_real,pairFlip_iso,
    ← add_mul,hyperbolic_weight,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem boost_bound (t : ℝ) (l : List (Fin k)) (X : Twin k J)
    (h : ∀ j ∈ l, oddAt j X) :
    schmidtSum (boost t l X) ≤ Real.exp (2 * |t| * l.length) * schmidtSum X := by
  induction l with
  | nil => simp [boost]
  | cons j l ih =>
    rw [boost,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      Real.exp_add,mul_comm (Real.exp _),mul_assoc]
    have hp : oddAt j (boost t l X) := by
      have hb (p : List (Fin k)) : oddAt j (boost t p X) := by
        induction p with
        | nil => exact h j (by simp)
        | cons r p ih =>
          intro a b
          intro hne
          by_contra hn
          have h₁ := not_not.mp (mt (ih a b) hn)
          have h₂ := not_not.mp (mt (ih (flipCopy {r} a) (flipCopy {r} b))
            (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hn))
          apply hne
          simp [boost,boostSite,hyperbolicGate,pairFlip,h₁,h₂]
      exact hb l
    rw [boost_odd _ hp]
    exact (hyperbolic_bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi))) (Real.exp_pos _).le)

theorem boost_mark_bound (t : ℝ) (l : List (Fin k)) (X : Twin k J)
    (h : ∀ j ∈ l, oddAt j X) :
    schmidtSum (boost t l X - X) ≤ 2 * Real.exp (2 * |t| * l.length) * schmidtSum X := by
  rw [mul_assoc,two_mul]
  have hg : 1 ≤ Real.exp (2 * |t| * l.length) := Real.one_le_exp_iff.mpr (by positivity)
  exact (schmidt_sub _ _).trans (add_le_add (boost_bound t l X h)
    (le_mul_of_one_le_left (schmidt_nonneg _) hg))

end Monitoring
