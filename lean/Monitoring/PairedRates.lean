import Monitoring.InstrumentTwin
import Monitoring.SchmidtHom

/-! The sharp geometric mean constant when the two record bounds differ. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
open scoped ComplexOrder

theorem bilinear_rate {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*x ≤ t^2*y+z) : x^2 ≤ y*z := by
  rcases hy.eq_or_lt with he | hp
  · subst y
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hz := h 0 (by norm_num)
    have h2 := h ((z + 1)/x) (div_nonneg (by linarith) hx)
    rw [mul_assoc,div_mul_cancel₀ _ h0] at h2
    linarith
  · have h2 := h (x/y) (div_nonneg hx hy)
    have h3 := mul_le_mul_of_nonneg_right h2 hy
    rw [add_mul,mul_assoc (2 * _),mul_comm x y,← mul_assoc, mul_assoc 2,
      div_mul_cancel₀ _ hp.ne',mul_assoc ((x/y)^2),← pow_two,← mul_pow,
      div_mul_cancel₀ _ hp.ne'] at h3
    nlinarith

variable {D J F Ω : Type*} [Fintype D] [Fintype J] [Fintype F]
  [MeasurableSpace Ω] {ξ : Measure Ω} {a b : ℝ}
  {A : Ω → Matrix F D ℂ} {B : Ω → Matrix F J ℂ}

theorem recordedBound.mono (h : recordedBound ξ A a) (hab : a ≤ b) :
    recordedBound ξ A b := by
  refine ⟨h.1,?_⟩
  intro H hH
  obtain ⟨hi,he⟩ := h.2 H hH
  exact ⟨hi,he.trans (mul_le_mul_of_nonneg_right hab (Complex.nonneg_iff.mp
    (positive_trace hH)).1)⟩

omit [MeasurableSpace Ω] in
theorem scaled_mass (K : Matrix F D ℂ) (H : Matrix D D ℂ) (t : ℝ) :
    ((t:ℂ) • K * H * ((t:ℂ) • K)ᴴ).trace.re = t^2 * (K * H * Kᴴ).trace.re := by
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

variable [DecidableEq D] [DecidableEq F]

theorem recorded_rates (hA : recordedBound ξ A a) (hB : recordedBound ξ B b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (M : Matrix D J ℂ) :
    Integrable (fun ω => schmidtSum (A ω * M * (B ω)ᴴ)) ξ ∧
    (∫ ω, schmidtSum (A ω * M * (B ω)ᴴ) ∂ξ) ≤ Real.sqrt (a*b) * schmidtSum M := by
  obtain ⟨H,P,hH,hP,ht,hp,h⟩ := instrument_majorant (F:=F) M
  obtain ⟨hi,hu⟩ := hA.2 H hH
  obtain ⟨hj,hv⟩ := hB.2 P hP
  rw [ht] at hu
  rw [hp] at hv
  have hf := (recorded_pair (hA.mono (le_max_left a b)) (hB.mono (le_max_right a b)) M).1
  let f := fun ω => schmidtSum (A ω * M * (B ω)ᴴ)
  have hf0 : 0 ≤ ∫ ω, f ω ∂ξ := integral_nonneg fun ω => schmidt_nonneg _
  have aux (t : ℝ) (h0 : 0 ≤ t) :
      2*t*(∫ ω, f ω ∂ξ) ≤ t^2*(a * schmidtSum M) + b * schmidtSum M := by
    have hPt (ω : Ω) : (2*t)*f ω ≤ t^2 * mass A H ω + mass B P ω := by
      have g := h ((t:ℂ) • A ω) (B ω)
      rw [scaled_mass,Matrix.smul_mul,Matrix.smul_mul,schmidt_smul_nn t h0] at g
      rw [mul_assoc]
      exact g
    have he := integral_mono (hf.const_mul (2*t)) ((hi.const_mul (t^2)).add hj) hPt
    simp only [Pi.add_apply,integral_const_mul,integral_add (hi.const_mul (t^2)) hj] at he
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hv)
  refine ⟨hf,?_⟩
  have e := bilinear_rate hf0 (mul_nonneg ha (schmidt_nonneg M)) aux
  apply (sq_le_sq₀ hf0 (mul_nonneg (Real.sqrt_nonneg _) (schmidt_nonneg M))).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  exact e.trans_eq (by ring)

end Monitoring
