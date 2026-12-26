import BondMultiCircuit

/-! The exact linear Gaussian readout at either sign of Q = n - 1/2.
Both normalizations and the odd overlap are evaluated explicitly. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Real Frame
open scoped ComplexConjugate
variable {γ τ φ θ ψ s : ℝ}

def meter (γ τ φ θ s : ℝ) (x : ℝ) :=
  localAmplitude γ τ φ (whiteStep τ x) θ s

theorem meter_entries (γ τ φ θ s : ℝ) : Measurable (meter γ τ φ θ s) := by
  unfold meter localAmplitude whiteStep
  fun_prop

theorem meter_real (γ τ φ θ s x : ℝ) :
    Complex.normSq (meter γ τ φ θ s x) =
      exp ((s * √γ * cos φ) * whiteStep τ x + -(γ*τ/2*cos φ^2)) := by
  rw [meter,localAmplitude,Complex.normSq_eq_norm_sq,Complex.norm_exp,pow_two,← Real.exp_add]
  congr 1
  simp only [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.I_re,
    Complex.one_re,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul]
  ring

theorem meter_unit (hg : 0 ≤ γ) (ht : 0 ≤ τ) (hs : s^2 = 1) (φ θ : ℝ) :
    Integrable (fun x => star (meter γ τ φ θ s x) * meter γ τ φ θ s x) white ∧
    (∫ x, star (meter γ τ φ θ s x) * meter γ τ φ θ s x ∂white) = 1 := by
  simp only [Complex.star_def,← Complex.normSq_eq_conj_mul_self,meter_real]
  obtain ⟨hi,he⟩ := gaussian_moment ht (s * √γ * cos φ) (-(γ*τ/2*cos φ^2))
  refine ⟨hi.ofReal,?_⟩
  rw [integral_complex_ofReal,he,mul_pow,mul_pow,hs,Real.sq_sqrt hg]
  rw [show τ*(1*γ*cos φ^2)/2 + -(γ*τ/2*cos φ^2) = 0 by ring]
  simp

theorem meter_law (hg : 0 ≤ γ) (ht : 0 ≤ τ) (φ θ ψ : ℝ) :
    SiteLaw white (meter γ τ φ θ (-1)) (meter γ τ φ ψ 1) ((γ*cos φ^2/2)*τ) := by
  refine ⟨meter_entries ..,meter_entries ..,meter_unit hg ht (by norm_num) _ _,
    meter_unit hg ht (by norm_num) _ _,?_⟩
  simp only [meter,local_amplitude_product,neg_mul]
  simp [integrable_const]

variable {k : ℕ} {I : Type*} [DecidableEq I] {ends : I → Occ k}

theorem Circuit.gaussian (i : Fin k) (hg : 0 ≤ γ) (ht : 0 ≤ τ) (φ θ ψ : ℝ) :
    Circuit ends white (fun _ w =>
      twoValues i (Bond.meter γ τ φ θ (-1) w) (Bond.meter γ τ φ ψ 1 w)) 0 0
      (atom i ((γ*cos φ^2/2)*τ)) :=
  .meter i (meter_law hg ht φ θ ψ)

end Monitoring.Bond