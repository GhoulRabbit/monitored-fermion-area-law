import BondMultiBrownian

/-! A variable number of projections has a single label space.
Only the first q entries vary. They carry unweighted counting measure. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Refine
open scoped Classical
variable {Ω Λ J : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype J]
    {ξ : Measure Ω} {W : ℝ → Ω → ℝ} {T : ℝ} {n : ℕ} {t : ℕ → ℝ}

def padLights (q : ℕ) (v : Fin q → Bool) (i : ℕ) :=
  if h : i < q then v ⟨i,h⟩ else false

def lampLaw (q : ℕ) := (Measure.pi fun _ : Fin q => (Measure.count : Measure Bool)).map (padLights q)

instance lampLaw_finite (q : ℕ) : IsFiniteMeasure (lampLaw q) := by
  unfold lampLaw
  infer_instance

theorem pad_measurable (q : ℕ) : Measurable (padLights q) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < q
  · simp only [padLights,dif_pos h]
    exact measurable_pi_apply _
  simp only [padLights,dif_neg h]
  exact measurable_const

theorem lampLaw_read (q : ℕ) :
    MeasurePreserving (fun x : ℕ → Bool => fun i : Fin q => x i.val) (lampLaw q)
      (Measure.pi fun _ : Fin q => (Measure.count : Measure Bool)) := by
  have hm : Measurable (fun x : ℕ → Bool => fun i : Fin q => x i.val) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  refine ⟨hm,?_⟩
  rw [lampLaw,Measure.map_map hm (pad_measurable q)]
  have he : (fun x : ℕ → Bool => fun i : Fin q => x i.val) ∘ padLights q = id := by
    funext x i
    simp [padLights]
  rw [he,Measure.map_id]

def sourceLaw (J : Type) [Fintype J] (ξ : Measure Ω) (q : ℕ) :=
  (Measure.pi fun _ : J => ξ).prod (lampLaw q)

instance sourceLaw_finite [IsProbabilityMeasure ξ] (q : ℕ) :
    IsFiniteMeasure (sourceLaw J ξ q) := by
  unfold sourceLaw
  infer_instance

theorem WienerInput.fixed [IsProbabilityMeasure ξ] (hw : WienerInput ξ W T)
    (J : Type) [Fintype J] (q : ℕ) :
    WienerLaw (sourceLaw J ξ q) (fun j s v => W s (v.1 j)) (fun i v => v.2 i) q T := by
  intro n t hs hu ht
  exact (hw.channels J hs hu ht).prod (lampLaw_read q)

end Monitoring.Bond
