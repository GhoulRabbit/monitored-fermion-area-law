import RefineMomentStep

/-! # Exact mixed and quadratic moments of a frozen affine Itô step. -/
noncomputable section
namespace Monitoring.Refine
open MeasureTheory Bond Filter Topology
open scoped ComplexConjugate

theorem affine_sq {t : ℝ} (ht : 0 ≤ t) (p q : ℂ) :
    Integrable (fun x => star (p+q*delta t x) * (p+q*delta t x)) white ∧
    (∫ x, star (p+q*delta t x) * (p+q*delta t x) ∂white) =
      star p * p + star q * q * (t:ℂ) := by
  have he (x : ℝ) : star (p+q*delta t x) * (p+q*delta t x) =
      star p * p + (star p * q + star q * p) * delta t x +
      (star q * q) * delta t x ^ 2 := by
    simp only [star_add,star_mul,Complex.star_def,delta,Complex.conj_ofReal]
    ring
  have hi := (integrable_const (μ:=white) (star p*p)).add
    ((delta_integrable t).const_mul (star p*q + star q*p))
  change Integrable (fun x => star p*p + (star p*q+star q*p) * delta t x) white at hi
  have hj := (delta_sq_integrable t).const_mul (star q*q)
  simp_rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_add (integrable_const _) ((delta_integrable t).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,delta_mean,delta_sq_mean ht]
  simp

theorem affine_exp {t : ℝ} (ht : 0 ≤ t) (p q u v : ℂ) :
    Integrable (fun x => star (p+q*delta t x) * sample t u v x) white ∧
    (∫ x, star (p+q*delta t x) * sample t u v x ∂white) =
      (star p + star q*(t:ℂ)*u)*Complex.exp ((t:ℂ)*u^2/2+v) := by
  have he (x : ℝ) : star (p+q*delta t x) * sample t u v x =
      star p * sample t u v x + star q * (delta t x * sample t u v x) := by
    simp only [star_add,star_mul,Complex.star_def,delta,Complex.conj_ofReal]
    ring
  have hi := (sample_integrable ht u v).const_mul (star p)
  have hj := (delta_sample ht u v).1.const_mul (star q)
  simp_rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,sample_mean ht,
    (delta_sample ht u v).2]
  ring

theorem drift_balance (w : ℂ) (a b t : ℝ) :
    star (itoDrift w a b * t) + itoDrift w a b * t +
      star (w*b) * (w*b) * (t:ℂ) = 0 := by
  simp only [itoDrift,Complex.star_def,map_mul,map_sub,map_div₀,map_neg,map_pow,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem drift_log (w : ℂ) (a b t : ℝ) :
    (t:ℂ)*(w*b)^2/2 + offset w a b t = itoDrift w a b * t := by
  rw [offset_drift]
  unfold itoDrift phase
  ring

theorem ito_square {t : ℝ} (ht : 0 ≤ t) (w : ℂ) (a b : ℝ) :
    Integrable (fun x => star (itoValue w a b t (whiteStep t x)) *
      itoValue w a b t (whiteStep t x)) white ∧
    (∫ x, star (itoValue w a b t (whiteStep t x)) * itoValue w a b t (whiteStep t x) ∂white) =
      1 + star (itoDrift w a b * t) * (itoDrift w a b * t) := by
  have h := affine_sq ht (1+itoDrift w a b * t) (w*b)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [star_add,star_one]
  linear_combination drift_balance w a b t

theorem ito_mixed {t : ℝ} (ht : 0 ≤ t) (w : ℂ) (a b : ℝ) :
    Integrable (fun x => star (itoValue w a b t (whiteStep t x)) * response w a b t x) white ∧
    (∫ x, star (itoValue w a b t (whiteStep t x)) * response w a b t x ∂white) =
      (1 - itoDrift w a b * t) * Complex.exp (itoDrift w a b * t) := by
  have h := affine_exp ht (1+itoDrift w a b * t) (w*b) (w*b) (offset w a b t)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [star_add,star_one,drift_log]
  congr 1
  linear_combination drift_balance w a b t


end Monitoring.Refine
