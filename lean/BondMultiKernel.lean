import BondMultiLights
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Latent clock paths and reference records share one sample
space even when the number of binary labels is random. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Refine
open scoped Classical
variable {Ω Λ J : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype J]
    {ξ : Measure Ω} {W : ℝ → Ω → ℝ} {T : ℝ} {n : ℕ} {t : ℕ → ℝ}

variable {ρ : Measure Λ} {q : Λ → ℕ} [IsProbabilityMeasure ξ]

abbrev Raw (Λ J Ω : Type) := Λ × (J → Ω) × (ℕ → Bool)

def recordKernel (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    {q : Λ → ℕ} (hq : Measurable q) : Kernel Λ (Raw Λ J Ω) where
  toFun z := (sourceLaw J ξ (q z)).map (Prod.mk z)
  measurable' := by
    have he : Measurable (fun p : Λ × ℕ => (sourceLaw J ξ p.2).map (Prod.mk p.1)) :=
      measurable_from_prod_countable (fun i => Measurable.map_prodMk_left (ν:=sourceLaw J ξ i))
    exact he.comp (measurable_id.prodMk hq)

theorem recordKernel_apply (hq : Measurable q) (z : Λ) :
    recordKernel J ξ hq z = (sourceLaw J ξ (q z)).map (Prod.mk z) := rfl

instance recordKernel_finite (hq : Measurable q) (z : Λ) :
    IsFiniteMeasure (recordKernel J ξ hq z) := by
  rw [recordKernel_apply]
  infer_instance

theorem recordKernel_snd (hq : Measurable q) (z : Λ) :
    MeasurePreserving Prod.snd (recordKernel J ξ hq z) (sourceLaw J ξ (q z)) := by
  refine ⟨measurable_snd,?_⟩
  rw [recordKernel_apply,Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id

theorem recordKernel_fst [MeasurableSingletonClass Λ] (hq : Measurable q) (z : Λ) :
    ∀ᵐ v ∂recordKernel J ξ hq z, v.1 = z := by
  rw [recordKernel_apply,ae_map_iff measurable_prodMk_left.aemeasurable
    (show MeasurableSet {v : Raw Λ J Ω | v.1 = z} from measurable_fst (measurableSet_singleton z))]
  exact Filter.Eventually.of_forall fun _ => rfl

theorem WienerInput.conditional (hw : WienerInput ξ W T)
    (J : Type) [Fintype J] (hq : Measurable q) (z : Λ) :
    WienerLaw (recordKernel J ξ hq z) (fun j s v => W s (v.2.1 j))
      (fun i v => v.2.2 i) (q z) T := by
  intro n t hs hu ht
  exact (hw.fixed J (q z) n t hs hu ht).comp (recordKernel_snd hq z)

def reference (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (ρ : Measure Λ) {q : Λ → ℕ} (hq : Measurable q) :=
  recordKernel J ξ hq ∘ₘ ρ

instance reference_sigma [IsProbabilityMeasure ρ] (hq : Measurable q) :
    SigmaFinite (reference J ξ ρ hq) := by
  let E := fun i => {v : Raw Λ J Ω | q v.1 = i}
  have he (i) : MeasurableSet (E i) := (hq.comp measurable_fst) (measurableSet_singleton i)
  refine ⟨⟨⟨E,fun _ => trivial,?_,?_⟩⟩⟩
  · intro i
    rw [reference,Measure.bind_apply (he i) (Kernel.aemeasurable _)]
    calc
      _ ≤ ∫⁻ _ : Λ, sourceLaw J ξ i Set.univ ∂ρ := by
        apply lintegral_mono
        intro z
        change recordKernel J ξ hq z (E i) ≤ sourceLaw J ξ i Set.univ
        rw [recordKernel_apply,Measure.map_apply measurable_prodMk_left (he i)]
        by_cases h : q z = i
        · rw [h]
          exact measure_mono (Set.subset_univ _)
        have hz : Prod.mk z ⁻¹' E i = ∅ := by ext; simp [E,h]
        rw [hz,measure_empty]
        exact bot_le
      _ < ⊤ := by simp [measure_lt_top]
  ext v
  simp [E]

end Monitoring.Bond
