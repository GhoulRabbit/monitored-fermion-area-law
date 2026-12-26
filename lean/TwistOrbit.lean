import TwistMask
import Mathlib.Tactic.LinearCombination

/-! The local two-site identity for opposite real boosts. -/
noncomputable section
namespace Monitoring.Twist

def g (s : ℝ) (z x y : ℂ) : ℂ :=
  (Real.cosh (2*s) : ℂ) * x + (Real.sinh (2*s) : ℂ) * (z * y)

theorem g_neg (s : ℝ) (z x y : ℂ) : g (-s) z x y =
    (Real.cosh (2*s) : ℂ) * x - (Real.sinh (2*s) : ℂ) * (z * y) := by
  simp [g,sub_eq_add_neg]

theorem g_pair (s : ℝ) {z : ℂ} (hz : star z = z) (hs : z * z = 1)
    (x y u v : ℂ) :
    star (g s z x u) * g (-s) z y v + star (g s z u x) * g (-s) z v y =
      star x * y + star u * v := by
  rw [g_neg,g_neg]
  have e : (Real.cosh (2*s) : ℂ)^2 - (Real.sinh (2*s) : ℂ)^2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (2*s)
  calc
    _ = ((Real.cosh (2*s) : ℂ)^2 - (Real.sinh (2*s) : ℂ)^2 * (z*z)) *
          (star x * y + star u * v) := by
      simp only [g,star_add,StarMul.star_mul,hz,show ∀ r : ℝ, star (r : ℂ) = r from fun _ => by rw [Complex.star_def,Complex.conj_ofReal]]
      ring
    _ = _ := by rw [hs,mul_one,e,one_mul]

theorem g_cut (s : ℝ) {z : ℂ} (hz : star z = z) (hs : z * z = 1)
    (x y : ℂ) :
    star (g s z x 0) * g (-s) z y 0 - star (g s z 0 x) * g (-s) z 0 y =
      (Real.cosh (4*s) : ℂ) * (star x * y) := by
  rw [g_neg,g_neg]
  have e : (Real.cosh (2*s) : ℂ)^2 + (Real.sinh (2*s) : ℂ)^2 = (Real.cosh (4*s) : ℂ) := by
    rw [show 4*s=2*(2*s) by ring, Real.cosh_two_mul (2*s)]
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  calc
    _ = ((Real.cosh (2*s) : ℂ)^2 + (Real.sinh (2*s) : ℂ)^2 * (z*z)) *
          (star x * y) := by
      simp only [g,star_add,StarMul.star_mul,hz,star_zero,show ∀ r : ℝ, star (r : ℂ) = r from fun _ => by rw [Complex.star_def,Complex.conj_ofReal]]
      ring
    _ = _ := by rw [hs,mul_one,e]

end Monitoring.Twist

/-! Pairing adjacent occupation records along an exact flip orbit. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def term (q : Occ k) (X Y : Twin k J) (a b : Occ k × J) : ℝ :=
  wgt q a.1 b.1 * (star (X a b) * Y a b).re

def price (s : ℝ) (q : Occ k) (j : Fin k) : ℝ :=
  if j ∈ q then Real.cosh (4*s) else 1

variable {j : Fin k} {a b : Occ k × J}

theorem first (hj : j ∈ a.1 ∆ b.1) (s : ℝ) (X : Twin k J) :
    boostSite s j X a b =
      g s (jwSign j (a.1 ∆ b.1)) (X a b) (X (flipCopy {j} a) (flipCopy {j} b)) := by
  simp only [boostSite,of_apply,if_pos hj,hyperbolicGate,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,g,pairFlip]

theorem second (hj : j ∈ a.1 ∆ b.1) (s : ℝ) (X : Twin k J) :
    boostSite s j X (flipCopy {j} a) (flipCopy {j} b) =
      g s (jwSign j (a.1 ∆ b.1)) (X (flipCopy {j} a) (flipCopy {j} b)) (X a b) := by
  simp only [boostSite,of_apply,flipCopy,Equiv.coe_fn_mk,xor_both,if_pos hj,
    hyperbolicGate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,g,pairFlip,xor_twice,
    Prod.mk.eta]

theorem price_pair (s : ℝ) (q : Occ k) (j : Fin k) (X Y : Twin k J)
    (h : j ∈ q → empty {j} X ∧ empty {j} Y) (a b : Occ k × J) :
    term q (boostSite s j X) (boostSite (-s) j Y) a b +
      term q (boostSite s j X) (boostSite (-s) j Y) (flipCopy {j} a) (flipCopy {j} b) =
    price s q j * (term q X Y a b + term q X Y (flipCopy {j} a) (flipCopy {j} b)) := by
  have wt : wgt q (flipCopy {j} a).1 (flipCopy {j} b).1 =
      if j ∈ q then - wgt q a.1 b.1 else wgt q a.1 b.1 := wgt_toggle q a.1 b.1 j
  by_cases hj : j ∈ a.1 ∆ b.1
  · simp only [term,wt,first hj,second hj,price]
    let z := jwSign j (a.1 ∆ b.1)
    have hz : star z = z := jw_star _ _
    have hs : z*z = 1 := jw_square _ _
    by_cases hq : j ∈ q
    · have he := h hq
      have zero (Z : Twin k J) (e : empty {j} Z) (a b : Occ k × J)
          (hb : j ∈ b.1) : Z a b = 0 := by
        by_contra hh
        exact disjoint_left.mp (e _ _ hh) (mem_singleton_self j) hb
      simp only [if_pos hq]
      by_cases hb : j ∈ b.1
      · rw [zero X he.1 _ _ hb,zero Y he.2 _ _ hb]
        have e := congrArg Complex.re (g_cut s hz hs
          (X (flipCopy {j} a) (flipCopy {j} b)) (Y (flipCopy {j} a) (flipCopy {j} b)))
        rw [Complex.sub_re,Complex.mul_re (Real.cosh (4*s) : ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
        simp only [star_zero,mul_zero,Complex.zero_re]
        unfold z at e
        linear_combination -wgt q a.1 b.1 * e
      · have hb' : j ∈ (flipCopy {j} b).1 := by simp [flipCopy,mem_symmDiff,hb]
        rw [zero X he.1 _ _ hb',zero Y he.2 _ _ hb']
        have e := congrArg Complex.re (g_cut s hz hs (X a b) (Y a b))
        rw [Complex.sub_re,Complex.mul_re (Real.cosh (4*s) : ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
        simp only [star_zero,mul_zero,Complex.zero_re]
        unfold z at e
        linear_combination wgt q a.1 b.1 * e
    · simp only [if_neg hq]
      have e := congrArg Complex.re (g_pair s hz hs (X a b) (Y a b)
        (X (flipCopy {j} a) (flipCopy {j} b)) (Y (flipCopy {j} a) (flipCopy {j} b)))
      rw [Complex.add_re,Complex.add_re] at e
      unfold z at e
      linear_combination wgt q a.1 b.1 * e
  · have hsub (e : j ∈ q) : ¬ q ⊆ a.1 ∆ b.1 := fun le => hj (le e)
    by_cases hq : j ∈ q
    · simp [term,wt,hq,wgt,flipCopy,xor_both,hsub hq]
    · simp [term,price,hq,boostSite,flipCopy,xor_both,hj]

end Monitoring.Twist
