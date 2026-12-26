import BondMultiODE

/-! Differentiation of the squared mass in the original basis.
No commutation of the two Hermitian summands of the pencil is used. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset NormedSpace
open scoped ComplexConjugate
variable {V : Type*} [Fintype V] {f g : ℝ → V → ℂ} {x y : V → ℂ} {t : ℝ}

theorem dot_real_deriv (df : HasDerivAt f x t) (dg : HasDerivAt g y t) :
    HasDerivAt (fun u => (star (f u) ⬝ᵥ g u).re)
      ((star x ⬝ᵥ g t).re + (star (f t) ⬝ᵥ y).re) t := by
  have hs (i : V) : HasDerivAt (fun u => star (f u i)) (star (x i)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp df i)
  have h : HasDerivAt (fun u => star (f u) ⬝ᵥ g u)
      (star x ⬝ᵥ g t + star (f t) ⬝ᵥ y) t := by
    simp only [dotProduct,Pi.star_apply,← sum_add_distrib]
    exact HasDerivAt.sum fun i _ => (hs i).mul (hasDerivAt_pi.mp dg i)
  rw [← Complex.add_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem deriv_square (df : HasDerivAt f x t) :
    HasDerivAt (fun u => squareMass (f u)) (driftPair (f t) x) t := by
  have hh := dot_real_deriv df df
  rw [star_dotProduct x (f t),Complex.star_def,Complex.conj_re] at hh
  simpa only [star_self_mass,Complex.ofReal_re,driftPair,two_mul] using hh

theorem deriv_drift (df : HasDerivAt f x t) (dg : HasDerivAt g y t) (he : g t = x) :
    HasDerivAt (fun u => driftPair (f u) (g u))
      (2*squareMass x + driftPair (f t) y) t := by
  have hh := (dot_real_deriv df dg).const_mul 2
  rw [he,star_self_mass,Complex.ofReal_re,mul_add] at hh
  exact hh

variable [DecidableEq V]
attribute [local instance] Matrix.linftyOpSemiNormedRing Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

def orbit (B : Operator V) (v : V → ℂ) (t : ℝ) := exp ℝ (t • B) *ᵥ v

theorem orbit_deriv (B : Operator V) (v : V → ℂ) (t : ℝ) :
    HasDerivAt (orbit B v) (B *ᵥ orbit B v t) t := by
  let H : Operator V →ₗ[ℝ] (V → ℂ) :=
    { toFun := fun A => A *ᵥ v
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun c A => smul_mulVec_assoc _ _ _ }
  rw [orbit,mulVec_mulVec]
  exact H.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' B t)

theorem velocity_deriv (B : Operator V) (v : V → ℂ) (t : ℝ) :
    HasDerivAt (fun u => B *ᵥ orbit B v u) (B *ᵥ (B *ᵥ orbit B v t)) t := by
  let H := (B.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  exact H.hasFDerivAt.comp_hasDerivAt t (orbit_deriv B v t)

theorem mass_deriv (B : Operator V) (v : V → ℂ) (t : ℝ) :
    HasDerivAt (fun u => squareMass (orbit B v u))
      (driftPair (orbit B v t) (B *ᵥ orbit B v t)) t :=
  deriv_square (orbit_deriv B v t)

theorem mass_deriv2 (B : Operator V) (v : V → ℂ) (t : ℝ) :
    HasDerivAt (fun u => driftPair (orbit B v u) (B *ᵥ orbit B v u))
      (2*squareMass (B *ᵥ orbit B v t) +
        driftPair (orbit B v t) (B *ᵥ (B *ᵥ orbit B v t))) t :=
  deriv_drift (orbit_deriv B v t) (velocity_deriv B v t) rfl

end Monitoring.Bond