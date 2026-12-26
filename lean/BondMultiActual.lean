import BondMultiObserved
import BondMultiAgreement
import RefineStationary

/-! The conditional laws used in the analytic estimate and in the
nested-grid comparison are the same physical record measure. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k}
    {W : ℝ → Ω → ℝ} {h ν g T a μ : ℝ}

theorem actual_schedule [Nonempty J] [NeZero k]
    (ha : 0 < a) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T)
    (hf : Limits ends F h ν (a-μ)) (n : ℕ) (z : Clock k) :
    schedule ends (recordKernel J ξ (number_measurable k) z)
      (switched F (watch W) label T (rings T z) n) (sitesHit z) h ν a (μ*T) := by
  have hT : 0 < T := ht.symm ▸ (by positivity : 0 < 1/(2*a))
  have hp := switched_paid hf hT.le (ordered_rings hT.le z) (hw.recorded J z) n
  rw [rings_sites] at hp
  obtain ⟨d,v,p,hp,hd,hv,he⟩ := hp
  refine ⟨d,v,p,hp.program (hw.empty hT z),?_,?_,?_⟩
  · rwa [← ht]
  · rwa [← ht]
  intro i
  rw [← ht,← sub_mul]
  exact he i

theorem actual_layer [Nonempty J] [NeZero k]
    (ha : 0 < a) (hm : 0 ≤ μ) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T)
    (hf : Limits ends F h ν (a-μ)) (n : ℕ)
    (he : ∀ y, entrywise (recorded F W T n y)) :
    clockLayer ends (physicalLaw k J ξ μ T) (recorded F W T n) h ν a := by
  have hT : 0 < T := ht.symm ▸ (by positivity : 0 < 1/(2*a))
  refine ⟨he,Clock k,_,allClocks k (μ*T).toNNReal,recordKernel J ξ (number_measurable k),
    Prod.fst,sitesHit,μ*T,(fun z => switched F (watch W) label T (rings T z) n),
    inferInstance,fun _ => inferInstance,rfl,recordKernel_fst _,fun _ _ => rfl,?_,
    actual_schedule ha ht hw hf n⟩
  intro S
  have H := clock_probability (μ*T).toNNReal S
  rwa [Real.coe_toNNReal _ (mul_nonneg hm hT.le)] at H

theorem actual_sampled [Fintype I]
    (hT : 0 ≤ T) (hw : WienerInput ξ W T)
    (hd : Implements F D) (he : ∀ n, entrywise (recorded F W T n (activate univ)))
    (μ : ℝ) :
    Sampled D (watch W) label T (rings T) (allClocks k (μ*T).toNNReal)
      (recordKernel J ξ (number_measurable k))
      (fun n => recorded F W T n (activate univ)) := by
  refine ⟨he,Filter.Eventually.of_forall (fun z => ?_)⟩
  refine ⟨ordered_rings hT z,hw.recorded J z,fun n => ?_⟩
  filter_upwards [recordKernel_fst (J:=J) (ξ:=ξ) (number_measurable k) z] with v hv
  rw [recorded,hv,hd.physical hT (ordered_rings hT z)]

end Monitoring.Bond
