import Monitoring.SiteHamiltonian
import Mathlib.Tactic.LinearCombination
import Monitoring.TwinEigen
import Monitoring.BoostCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The site exponential on each of the two label spaces. -/
noncomputable section
namespace Monitoring
open Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*} {X : Twin k J} {j : Fin k}

theorem pairOdd (h : oddAt j X) : oddAt j (pairFlip j X) := by
  intro a b he
  have e : X (flipCopy {j} a) (flipCopy {j} b) ≠ 0 := by
    intro g
    exact he (by simp [pairFlip,g])
  simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using h _ _ e

def quarterAngle : ℂ := (Real.pi:ℂ) * Complex.I / 4

theorem quarter_values :
    Complex.exp (quarterAngle * 2) = Complex.I ∧
    Complex.exp (quarterAngle * (-2)) = -Complex.I := by
  have e : Complex.exp (quarterAngle * 2) = Complex.I := by
    rw [quarterAngle,show (Real.pi : ℂ) * Complex.I / 4 * 2 =
        ((Real.pi:ℂ)/2)*Complex.I by ring,Complex.exp_mul_I]
    simp
  rw [mul_neg,Complex.exp_neg,e]
  simp

variable [Fintype J] [DecidableEq J]

def siteFlow (z : ℂ) (j : Fin k) (X : Twin k J) :=
  applyTwin (NormedSpace.exp ℂ (z • siteG J j)) X

theorem siteFlow_even (z : ℂ) (h : evenAt j X) : siteFlow z j X = X := by
  have e : applyTwin (siteG J j) X = (0:ℂ) • X := by
    ext a b
    rw [siteG_action,zero_smul,Matrix.zero_apply]
    split
    next hp =>
      have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
        (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using not_not.mpr hp))
      simp [pairFlip,h₂]
    · rfl
  rw [siteFlow,applyTwin_eigen _ _ _ _ e,mul_zero,Complex.exp_zero,one_smul]

theorem siteG_odd (h : oddAt j X) :
    applyTwin (siteG J j) X = (2:ℂ) • pairFlip j X := by
  ext a b
  rw [siteG_action,Matrix.smul_apply,smul_eq_mul]
  split
  · rfl
  next hn =>
    have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hn))
    simp [pairFlip,h₂]

theorem siteFlow_odd (z : ℂ) (h : oddAt j X) :
    siteFlow z j X =
      ((Complex.exp (z*2) + Complex.exp (z*(-2))) / 2) • X +
      ((Complex.exp (z*2) - Complex.exp (z*(-2))) / 2) • pairFlip j X := by
  have e : applyTwin (siteG J j) (X + pairFlip j X) = (2:ℂ) • (X + pairFlip j X) := by
    rw [applyTwin_lin,siteG_odd h,siteG_odd (pairOdd h),pairFlip_square,smul_add,add_comm]
  have g : applyTwin (siteG J j) (X - pairFlip j X) = (-2:ℂ) • (X - pairFlip j X) := by
    rw [applyTwin_diff,siteG_odd h,siteG_odd (pairOdd h),pairFlip_square,neg_smul,
      smul_sub,neg_sub]
  have u := applyTwin_eigen _ _ z _ e
  have v := applyTwin_eigen _ _ z _ g
  rw [applyTwin_lin] at u
  rw [applyTwin_diff] at v
  unfold siteFlow
  ext a b
  have f := congrArg (fun M : Twin k J => M a b) u
  have l := congrArg (fun M : Twin k J => M a b) v
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at f l ⊢
  linear_combination f/2 + l/2

theorem site_quarter_odd (h : oddAt j X) : siteFlow quarterAngle j X = rotateSites {j} X := by
  rw [siteFlow_odd _ h,quarter_values.1,quarter_values.2,rotate_odd h]
  rw [show (Complex.I - -Complex.I) / 2 = Complex.I by ring,add_neg_cancel,
      zero_div,zero_smul,zero_add]

theorem site_real_odd (t : ℝ) (h : oddAt j X) : siteFlow t j X = boostSite t j X := by
  rw [siteFlow_odd _ h,boost_odd _ h]
  simp only [hyperbolicGate,Real.cosh_eq,Real.sinh_eq,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_mul,mul_neg,mul_comm (t:ℂ),neg_mul]


omit [Fintype J] [DecidableEq J] in
theorem sector_split (j : Fin k) (X : Twin k J) :
    ∃ Y Z : Twin k J, evenAt j Y ∧ oddAt j Z ∧ X = Y + Z := by
  refine ⟨Matrix.of (fun a b => if j ∈ a.1 ∆ b.1 then 0 else X a b),
    Matrix.of (fun a b => if j ∈ a.1 ∆ b.1 then X a b else 0),?_,?_,?_⟩
  · intro a b h he
    exact h (by simp [he])
  · intro a b h
    by_contra he
    exact h (by simp [he])
  · ext a b
    by_cases he : j ∈ a.1 ∆ b.1 <;> simp [he]

theorem site_quarter (j : Fin k) (X : Twin k J) :
    siteFlow quarterAngle j X = rotateSites {j} X := by
  obtain ⟨Y,Z,he,ho,rfl⟩ := sector_split j X
  have h : rotateSites {j} (Y+Z) = rotateSites {j} Y + rotateSites {j} Z := by
    ext a b
    simp [rotateSites,mul_add]
  rw [h,show siteFlow quarterAngle j (Y+Z) =
    siteFlow quarterAngle j Y + siteFlow quarterAngle j Z from applyTwin_lin _ _ _,
    siteFlow_even _ he,rotate_even he,site_quarter_odd ho]

theorem site_real (t : ℝ) (j : Fin k) (X : Twin k J) :
    siteFlow t j X = boostSite t j X := by
  obtain ⟨Y,Z,he,ho,rfl⟩ := sector_split j X
  have h : boostSite t j (Y+Z) = boostSite t j Y + boostSite t j Z := by
    ext a b
    by_cases h : j ∈ a.1 ∆ b.1 <;>
      simp [boostSite,h,hyperbolicGate,pairFlip,mul_add]
    ring
  rw [h,show siteFlow t j (Y+Z) = siteFlow t j Y + siteFlow t j Z from
    applyTwin_lin _ _ _,siteFlow_even _ he,boost_even _ he,site_real_odd t ho]

end Monitoring
