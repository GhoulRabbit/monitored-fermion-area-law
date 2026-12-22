import Monitoring.IsolatedSite

/-! Exact odd-sector decay for the monitored single site. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
open scoped ENNReal

def localAmplitude (γ τ φ y θ : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (((s * Real.sqrt γ * y / 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I) -
    ((γ*τ/8 : ℝ) : ℂ) * (1 + Complex.exp (((2*φ : ℝ) : ℂ) * Complex.I)) + θ * Complex.I)

theorem local_amplitude_product (γ τ φ y θ ψ : ℝ) :
    ‖localAmplitude γ τ φ y θ (-1) * localAmplitude γ τ φ y ψ 1‖ =
      Real.exp (-(γ * Real.cos φ ^ 2 / 2) * τ) := by
  unfold localAmplitude
  rw [norm_mul,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp only [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.I_re,
    Complex.one_re,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul]
  ring

variable {Ω D : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
  {γ τ φ μ : ℝ} {E : Set Ω} {u v : Ω → ℂ}

theorem odd_integral (hE : MeasurableSet E) (hμ : ξ.real E = Real.exp (-μ*τ))
    (hn : ∀ ω ∈ E, ∃ y θ ψ : ℝ, u ω = localAmplitude γ τ φ y θ (-1) ∧
      v ω = localAmplitude γ τ φ y ψ 1)
    (hr : ∀ ω ∉ E, u ω * v ω = 0) :
    Integrable (fun ω => ‖u ω * v ω‖) ξ ∧
    (∫ ω, ‖u ω * v ω‖ ∂ξ) = Real.exp (-(μ + γ * Real.cos φ ^ 2 / 2) * τ) := by
  have hfin : ξ E ≠ ∞ := by
    intro h
    rw [measureReal_def,h,ENNReal.toReal_top] at hμ
    exact (Real.exp_pos _).ne hμ
  have he : (fun ω => ‖u ω * v ω‖) =
      E.indicator (fun _ => Real.exp (-(γ * Real.cos φ ^ 2 / 2) * τ)) := by
    funext ω
    by_cases h : ω ∈ E
    · obtain ⟨y,θ,ψ,hu,hv⟩ := hn ω h
      rw [Set.indicator_of_mem h,hu,hv,local_amplitude_product]
    · rw [Set.indicator_of_not_mem h,hr ω h,norm_zero]
  rw [he,integrable_indicator_iff hE,integral_indicator_const _ hE,hμ,smul_eq_mul,
    ← Real.exp_add]
  exact ⟨integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hfin)),congrArg Real.exp (by ring)⟩

variable [Fintype D] [DecidableEq D]

theorem isolated_odd (p : D → Bool) (hu : Measurable u) (hv : Measurable v)
    (hE : MeasurableSet E) (hμ : ξ.real E = Real.exp (-μ*τ))
    (hn : ∀ ω ∈ E, ∃ y θ ψ : ℝ, u ω = localAmplitude γ τ φ y θ (-1) ∧
      v ω = localAmplitude γ τ φ y ψ 1)
    (hr : ∀ ω ∉ E, u ω * v ω = 0) (M : Matrix D D ℂ) :
    recordPrice ξ (fun ω => readout p (u ω) (v ω) * parityBlock p true M *
      (readout p (u ω) (v ω))ᴴ)
      (Real.exp (-(μ + γ * Real.cos φ ^ 2 / 2) * τ) * schmidtSum M) := by
  obtain ⟨hi,h⟩ := odd_integral hE hμ hn hr
  exact odd_price p hu hv hi h.le M

end Monitoring
