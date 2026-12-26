import RefineWiener

/-! An ordinary one-dimensional Wiener process is specified only by
measurable evaluations, its Gaussian increments and their independence.
The variance of Bond.white is 1/2. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Refine
open scoped Classical
variable {Ω Λ J : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype J]
    {ξ : Measure Ω} {W : ℝ → Ω → ℝ} {T : ℝ} {n : ℕ} {t : ℕ → ℝ}

def deltaAt (W : ℝ → Ω → ℝ) (t : ℕ → ℝ) (i : ℕ) (ω : Ω) :=
  W (t (i+1)) ω - W (t i) ω

structure WienerInput (ξ : Measure Ω) (W : ℝ → Ω → ℝ) (T : ℝ) : Prop where
  meas : ∀ s, Measurable (W s)
  law : ∀ s u, 0 ≤ s → s < u → u ≤ T →
    ξ.map (fun ω => W u ω - W s ω) = white.map (whiteStep (u-s))
  independent : ∀ (n : ℕ) (t : ℕ → ℝ), 0 ≤ t 0 → t n ≤ T →
    (∀ i < n, t i < t (i+1)) → ∀ E : Fin n → Set ℝ, (∀ i, MeasurableSet (E i)) →
      ξ (⋂ i : Fin n, deltaAt W t i.val ⁻¹' E i) =
        ∏ i : Fin n, ξ (deltaAt W t i.val ⁻¹' E i)

theorem normal_measurable (d : ℝ) : Measurable (Refine.normalize d) := by
  unfold Refine.normalize
  fun_prop

theorem normal_white (s : ℝ) (hs : 0 < s) :
    (white.map (whiteStep s)).map (Refine.normalize s) = white := by
  have hm : Measurable (whiteStep s) := by unfold whiteStep; fun_prop
  rw [Measure.map_map (normal_measurable s) hm]
  have he : Refine.normalize s ∘ whiteStep s = id := by
    funext x
    simp only [Function.comp_apply,Refine.normalize,whiteStep,id_eq]
    exact mul_div_cancel_left₀ x (by positivity)
  rw [he,Measure.map_id]

theorem point_bounds (ht : ∀ i < n, t i < t (i+1)) {i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega)).le

def vectorSample (W : ℝ → Ω → ℝ) (t : ℕ → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :=
  Refine.normalize (intervalLength t i.val) (deltaAt W t i.val ω)

theorem WienerInput.vector (hw : WienerInput ξ W T) (hs : 0 ≤ t 0) (hu : t n ≤ T)
    (ht : ∀ i < n, t i < t (i+1)) :
    MeasurePreserving (vectorSample W t n) ξ (Measure.pi fun _ : Fin n => white) := by
  have hm (i : ℕ) : Measurable (deltaAt W t i) := (hw.meas _).sub (hw.meas _)
  have hv : Measurable (vectorSample W t n) := measurable_pi_lambda _
    (fun i => (normal_measurable _).comp (hm i.val))
  refine ⟨hv,(Measure.pi_eq ?_).symm⟩
  intro s he
  let E := fun i : Fin n => Refine.normalize (intervalLength t i.val) ⁻¹' s i
  have hE (i : Fin n) : MeasurableSet (E i) := (normal_measurable _) (he i)
  have H : vectorSample W t n ⁻¹' Set.univ.pi s = ⋂ i : Fin n, deltaAt W t i.val ⁻¹' E i := by
    ext x
    simp [vectorSample,Set.mem_pi,E]
  rw [Measure.map_apply hv (MeasurableSet.univ_pi he),H,hw.independent n t hs hu ht E hE]
  refine prod_congr rfl fun i _ => ?_
  have hl : 0 ≤ t i.val := hs.trans (point_bounds ht (Nat.zero_le _) i.isLt.le)
  have hr : t (i.val+1) ≤ T := (point_bounds ht i.isLt le_rfl).trans hu
  have hx : ξ.map (deltaAt W t i.val) = white.map (whiteStep (intervalLength t i.val)) :=
    hw.law _ _ hl (ht _ i.isLt) hr
  rw [← Measure.map_apply (hm _) (hE i),hx]
  unfold E
  rw [← Measure.map_apply (normal_measurable _) (he i),
    normal_white (intervalLength t i.val) (sub_pos.mpr (ht i.val i.isLt))]

def channelSample (J : Type) (W : ℝ → Ω → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (v : J → Ω) (p : Fin n × J) := vectorSample W t n (v p.2) p.1

theorem WienerInput.channels [IsProbabilityMeasure ξ] (hw : WienerInput ξ W T)
    (J : Type) [Fintype J] (hs : 0 ≤ t 0) (hu : t n ≤ T) (ht : ∀ i < n, t i < t (i+1)) :
    MeasurePreserving (channelSample J W t n) (Measure.pi fun _ : J => ξ)
      (Measure.pi fun _ : Fin n × J => white) := by
  have hv := hw.vector hs hu ht
  have hm : Measurable (channelSample J W t n) := measurable_pi_lambda _ (fun p =>
    ((measurable_pi_apply p.1).comp hv.measurable).comp (measurable_pi_apply p.2))
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s he
  let E := fun j : J => Set.univ.pi fun i : Fin n => s (i,j)
  have hE (j) : MeasurableSet (E j) := MeasurableSet.univ_pi (fun i => he (i,j))
  have H : channelSample J W t n ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => vectorSample W t n ⁻¹' E j) := by
    ext v
    simp only [Set.mem_preimage,Set.mem_univ_pi,E,channelSample]
    exact ⟨fun h j i => h (i,j),fun h p => h p.2 p.1⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi he),H,Measure.pi_pi,Fintype.prod_prod_type_right]
  refine prod_congr rfl fun j _ => ?_
  rw [hv.measure_preimage (hE j).nullMeasurableSet]
  exact Measure.pi_pi _ _

end Monitoring.Bond
