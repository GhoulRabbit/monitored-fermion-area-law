import BondMultiTrajectory
import BondMultiKernel
import BondMultiTimes

/-! The actual product of site clocks, Wiener trajectories, and
the unweighted projection outcomes. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k}
    {W : ℝ → Ω → ℝ} {h ν g T a μ : ℝ}

abbrev Sample (k : ℕ) (J Ω : Type) := Raw (Clock k) J Ω

def physicalLaw (k : ℕ) (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (μ T : ℝ) : Measure (Sample k J Ω) :=
  reference J ξ (allClocks k (μ*T).toNNReal) (number_measurable k)

instance physicalLaw_sigma (k : ℕ) (μ T : ℝ) : SigmaFinite (physicalLaw k J ξ μ T) := by
  unfold physicalLaw
  infer_instance

def watch (W : ℝ → Ω → ℝ) (j : J) (t : ℝ) (v : Sample k J Ω) := W t (v.2.1 j)

def label (i : ℕ) (v : Sample k J Ω) := v.2.2 i

def recorded (F : Channels I J k) (W : ℝ → Ω → ℝ) (T : ℝ)
    (n : ℕ) (y : I → ℂ) (v : Sample k J Ω) :=
  switched F (watch W) label T (rings T v.1) n y v

theorem ordered_rings (hT : 0 ≤ T) (z : Clock k) : Ordered 0 T (rings T z) :=
  ⟨rings_sorted _ _,rings_bounds hT z⟩

theorem WienerInput.recorded (hw : WienerInput ξ W T) (J : Type) [Fintype J] (z : Clock k) :
    WienerLaw (recordKernel J ξ (number_measurable k) z) (watch W) label
      (rings T z).length T := by
  rw [rings_length]
  exact hw.conditional J _ z

omit [IsProbabilityMeasure ξ] in
theorem WienerInput.scalar (hw : WienerInput ξ W T) (ht : 0 < T) :
    MeasurePreserving (fun ω => Refine.normalize T (W T ω - W 0 ω)) ξ white := by
  have hm := (hw.meas T).sub (hw.meas 0)
  refine ⟨(normal_measurable _).comp hm,?_⟩
  have hx := hw.law 0 T le_rfl ht le_rfl
  rw [sub_zero] at hx
  rw [← Function.comp_def,← Measure.map_map (normal_measurable _) hm,hx,normal_white T ht]

theorem number_zero (z : Clock k) (hs : sitesHit z = ∅) : number z = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra hi
  have hh := (hit_set z i).mpr (Nat.pos_of_ne_zero hi)
  simp [hs] at hh

instance no_lamp_prob : IsProbabilityMeasure (lampLaw 0) := by
  constructor
  have hk := (lampLaw_read 0).measure_preimage MeasurableSet.univ.nullMeasurableSet
  have he : (Set.univ : Set (Fin 0 → Bool)) = Set.univ.pi (fun _ => Set.univ) := by
    ext; simp [Set.mem_pi]
  rw [Set.preimage_univ] at hk
  rw [hk,he,Measure.pi_pi]
  simp

theorem WienerInput.empty [Nonempty J] (hw : WienerInput ξ W T) (ht : 0 < T)
    (z : Clock k) (hs : sitesHit z = ∅) :
    ∃ f, MeasurePreserving f (recordKernel J ξ (number_measurable k) z) white := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hh := recordKernel_snd (J:=J) (ξ:=ξ) (number_measurable k) z
  rw [number_zero z hs,sourceLaw] at hh
  exact ⟨_,(hw.scalar ht).comp ((eval_law ξ j).comp ((fst_law _ _).comp hh))⟩

end Monitoring.Bond
