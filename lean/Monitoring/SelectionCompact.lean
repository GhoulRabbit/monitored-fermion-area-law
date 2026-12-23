import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Borel lifting along a continuous image of a compact metric space. -/
noncomputable section
namespace Monitoring
open Filter Topology Metric Set MeasureTheory

variable {X Y Ω : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace Ω]

omit [BorelSpace X] in
/-- Approximate a fibre to distance r, subject to an additional
measurable test on a fixed countable set of proposed centres. -/
private theorem approximate {f : X → Y} (hf : Continuous f)
    {u : Ω → Y} (hu : Measurable u) (r : ℝ) (ok : Ω → X → Prop)
    (test : ∀ x, MeasurableSet {ω | ok ω x})
    (reach : ∀ ω, ∃ x, f x = u ω ∧ ∀ z, dist x z < r → ok ω z)
    (hr : 0 < r) :
    ∃ g : Ω → X, Measurable g ∧ (∀ ω, ∃ x, f x = u ω ∧ dist x (g ω) ≤ r) ∧
      ∀ ω, ok ω (g ω) := by
  classical
  let d := TopologicalSpace.denseSeq X
  let P (ω : Ω) (i : ℕ) := u ω ∈ f '' closedBall (d i) r ∧ ok ω (d i)
  have hP (ω) : ∃ i, P ω i := by
    obtain ⟨x,hx,hz⟩ := reach ω
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hr
    exact ⟨i,⟨x,hi.le,hx⟩,hz _ hi⟩
  have hT (i) : MeasurableSet {ω | P ω i} := by
    have hc : IsCompact (closedBall (d i) r) := isClosed_closedBall.isCompact
    exact (hu (hc.image hf).isClosed.measurableSet).inter (test _)
  refine ⟨fun ω => d (Nat.find (hP ω)),(measurable_of_countable d).comp
    (measurable_find hP hT),?_,fun ω => (Nat.find_spec (hP ω)).2⟩
  intro ω
  obtain ⟨x,hx,fx⟩ := (Nat.find_spec (hP ω)).1
  exact ⟨x,fx,hx⟩

theorem compact_lift {f : X → Y} (hf : Continuous f)
    {u : Ω → Y} (hu : Measurable u) (hu' : ∀ ω, u ω ∈ range f) :
    ∃ g : Ω → X, Measurable g ∧ ∀ ω, f (g ω) = u ω := by
  classical
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n) : 0 < r n := pow_pos (by norm_num) _
  let S (n : ℕ) := {g : Ω → X // Measurable g ∧
    ∀ ω, ∃ x, f x = u ω ∧ dist x (g ω) ≤ r n}
  obtain ⟨g0,h0,b0,_⟩ := approximate hf hu (r 0) (fun _ _ => True)
    (by simp) (fun ω => by obtain ⟨x,h⟩ := hu' ω; exact ⟨x,h,fun _ _ => trivial⟩) (hr _)
  have step (n) (g : S n) :
      ∃ h : S (n+1), ∀ ω, dist (g.val ω) (h.val ω) ≤ 2 * r n := by
    obtain ⟨g',hg',d',step'⟩ := approximate hf hu (r (n+1))
      (fun ω z => dist (g.val ω) z ≤ 2*r n)
      (fun z => (g.property.1.dist (measurable_const (a := z))) measurableSet_Iic)
      (fun ω => by
        obtain ⟨x,hx,near⟩ := g.property.2 ω
        refine ⟨x,hx,fun z hz => ?_⟩
        rw [dist_comm] at near
        have eq : r (n+1) = r n * (1/2) := pow_succ _ _
        change dist (g.val ω) z ≤ 2 * r n
        linarith only [near,dist_triangle (g.val ω) x z,hz,eq,hr n]) (hr _)
    exact ⟨⟨g',hg',d'⟩,step'⟩
  let G : (n : ℕ) → S n :=
    Nat.rec (motive := S) ⟨g0,h0,b0⟩ (fun n g => (step n g).choose)
  have delta (ω : Ω) (n : ℕ) : dist ((G n).val ω) ((G (n+1)).val ω) ≤ 2*r n :=
    (step n (G n)).choose_spec ω
  have c (ω : Ω) : CauchySeq (fun n => (G n).val ω) :=
    cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (delta ω)
  choose g hg using fun ω => cauchySeq_tendsto_of_complete (c ω)
  refine ⟨g,measurable_of_tendsto_metrizable (fun n => (G n).property.1)
    (tendsto_pi_nhds.mpr hg),?_⟩
  intro ω
  choose x hx he using fun n => (G n).property.2 ω
  have hx' : Tendsto x atTop (𝓝 (g ω)) := by
    apply (hg ω).congr_dist
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_comm _ _).le.trans (he n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hc : Tendsto (fun n => f (x n)) atTop (𝓝 (f (g ω))) :=
    (hf.tendsto _).comp hx'
  simp_rw [hx] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

/-- A Borel choice on the image, with an arbitrary fallback outside it. -/
theorem compact_lift_on_range {f : X → Y} (hf : Continuous f)
    {u : Ω → Y} (hu : Measurable u) :
    ∃ g : Ω → X, Measurable g ∧ ∀ ω, u ω ∈ range f → f (g ω) = u ω := by
  classical
  let a : X := Classical.arbitrary X
  let A := {ω | u ω ∈ range f}
  have hA : MeasurableSet A := hu (isCompact_range hf).isClosed.measurableSet
  let v := A.piecewise u (fun _ => f a)
  have hv : Measurable v := hu.piecewise hA measurable_const
  have h (ω) : v ω ∈ range f := by
    by_cases ha : ω ∈ A
    · rw [show v ω = u ω from Set.piecewise_eq_of_mem _ _ _ ha]
      exact ha
    · rw [show v ω = f a from by simp [v,Set.piecewise,ha]]
      exact mem_range_self a
  obtain ⟨g,hg,eq⟩ := compact_lift hf hv h
  exact ⟨g,hg,fun ω hm => (eq ω).trans (Set.piecewise_eq_of_mem _ _ _ (show ω ∈ A from hm))⟩

end Monitoring
