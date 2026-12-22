import Monitoring.RecordContraction
import Monitoring.SchmidtMeasurable

/-! An integrated trace norm estimate for two recorded matrices. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory Finset
open scoped ComplexOrder
variable {D E F J Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

theorem constant_entries (M : Matrix D J ℂ) : entrywise (fun _ : Ω => M) :=
  fun _ _ => measurable_const

theorem entrywise.product [Fintype E] {K : Ω → Matrix D E ℂ} {L : Ω → Matrix E J ℂ}
    (hk : entrywise K) (hl : entrywise L) : entrywise (fun ω => K ω * L ω) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (hk i l).mul (hl l j)

theorem entrywise.adjoint {K : Ω → Matrix D J ℂ} (hk : entrywise K) :
    entrywise (fun ω => (K ω)ᴴ) := by
  intro i j
  simp only [conjTranspose_apply]
  exact (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp (hk j i)

variable [Fintype D] [Fintype J] [Fintype F]

def mass (K : Ω → Matrix F D ℂ) (H : Matrix D D ℂ) (ω : Ω) :=
  (K ω * H * (K ω)ᴴ).trace.re

def recordedBound (ξ : Measure Ω) (K : Ω → Matrix F D ℂ) (a : ℝ) : Prop :=
  entrywise K ∧ ∀ H : Matrix D D ℂ, H.PosSemidef →
    Integrable (mass K H) ξ ∧ (∫ ω, mass K H ω ∂ξ) ≤ a * H.trace.re

variable [DecidableEq D] [DecidableEq F]

theorem recorded_pair {A : Ω → Matrix F D ℂ} {B : Ω → Matrix F J ℂ} {a : ℝ}
    (hA : recordedBound ξ A a) (hB : recordedBound ξ B a) (M : Matrix D J ℂ) :
    Integrable (fun ω => schmidtSum (A ω * M * (B ω)ᴴ)) ξ ∧
    (∫ ω, schmidtSum (A ω * M * (B ω)ᴴ) ∂ξ) ≤ a * schmidtSum M := by
  obtain ⟨H,P,hH,hP,ht,hp,h⟩ := instrument_majorant (F:=F) M
  obtain ⟨hi,ha⟩ := hA.2 H hH
  obtain ⟨hj,hb⟩ := hB.2 P hP
  have hm := measurable_schmidt ((hA.1.product (constant_entries M)).product hB.1.adjoint)
  have he (ω : Ω) : schmidtSum (A ω * M * (B ω)ᴴ) ≤ (mass A H ω + mass B P ω) / 2 := by
    unfold mass
    linarith [h (A ω) (B ω)]
  have hs : Integrable (fun ω => (mass A H ω + mass B P ω)/2) ξ := (hi.add hj).div_const _
  have hu : Integrable (fun ω => schmidtSum (A ω * M * (B ω)ᴴ)) ξ := by
    apply hs.mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (schmidt_nonneg _)]
    exact he ω
  refine ⟨hu,(integral_mono hu hs he).trans ?_⟩
  rw [integral_div,integral_add hi hj]
  rw [ht] at ha
  rw [hp] at hb
  linarith

end Monitoring
