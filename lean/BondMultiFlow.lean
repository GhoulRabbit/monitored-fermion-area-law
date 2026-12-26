import BondMultiAct

/-! One-family estimates on an arbitrary protected odd subspace.
Subsequent factors need no positivity of their input. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}

variable [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}

structure Flow (J : Type*) [Fintype J] [DecidableEq J] (ξ : Measure Ω)
    (F : Finset I) (R : ℝ) (S : Occ k) (K : (I → ℂ) → Ω → Mat k) (c p : ℝ) : Prop where
  analytic : AnalyticBlock ξ F.toList R K c
  cost : ∀ b y, (∀ i ∈ F.toList, ‖y i‖ = R) → ∀ X : Twin k J, oddOn S X →
    recordPrice ξ (fun ω => actAt b K y ω X) (Real.exp (c-p) * schmidtSum X)

theorem flow_zero (ha : AnalyticBlock ξ F.toList R K c) : Flow J ξ F R S K c 0 := by
  refine ⟨ha,?_⟩
  intro b y hy X _
  rw [sub_zero]
  cases b
  · have hv := (ha.cost y (fun i hi => (hy i hi).le)).spectator (J:=J)
    exact ⟨(hv.1.product (constant_entries X)).product hv.1.transpose,recorded_same hv.recorded X⟩
  exact ha.physical y hy X

omit [DecidableEq I] [Fintype J] in
theorem leg_entries (b : Bool) (y : I → ℂ) (he : ∀ z, entrywise (K z)) :
    entrywise (secondLeg J b K y) := by
  cases b
  · exact (amp_entries (he _)).transpose
  exact (amp_entries (he _)).adjoint

set_option maxHeartbeats 450000 in
theorem Flow.fresh [SFinite ξ] [SFinite η] (hK : Flow J ξ F R S K c p)
    (hL : Flow J η F R S L d q)
    (hs : ∀ b y ω, ∀ X : Twin k J, oddOn S X → oddOn S (actAt b K y ω X)) :
    Flow J (ξ.prod η) F R S (fun z (v : Ω × Λ) => L z v.2 * K z v.1) (d+c) (q+p) := by
  have ha := hK.analytic.fresh hL.analytic
  refine ⟨ha,?_⟩
  intro b y hy X hx
  have hm := ((amp_entries (J:=J) (ha.entries y)).product (constant_entries X)).product
    (leg_entries (J:=J) b y ha.entries)
  rw [show d+c-(q+p) = (d-q)+(c-p) by ring,Real.exp_add,mul_assoc]
  refine (hK.cost b y hy X hx).step (a:=Real.exp (d-q)) (η:=η)
    (N:=fun v => actAt b (fun z (v : Ω × Λ) => L z v.2 * K z v.1) y v X)
    (Real.exp_pos _).le hm ?_
  intro ω
  simp only [actAt_mul]
  exact hL.cost b y hy _ (hs b y ω X hx)

theorem Flow.pull {f : Λ → Ω} (hK : Flow J ξ F R S K c p) (hf : MeasurePreserving f η ξ) :
    Flow J η F R S (fun z x => K z (f x)) c p := by
  refine ⟨hK.analytic.pull hf,?_⟩
  intro b y hy X hx
  have hm := hK.cost b y hy X hx
  refine ⟨hm.1.precompose hf.measurable,(hf.integrable_comp hm.2.1.aestronglyMeasurable).mpr
    hm.2.1,?_⟩
  have he := hm.2.2
  have hi := hm.2.1
  rw [← hf.map_eq] at hi he
  rw [integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable] at he
  exact he

end Monitoring.Bond