import BondUniform

/-! Integrate a conditional block price over clock times and omitted
diagonal noises. No independence between entries of the conditional
matrix is assumed. Zero padding of a countable label space allows the
number of projection outcomes to vary across schedules. -/
noncomputable section
namespace Monitoring.Bond
open Matrix MeasureTheory Finset Frame Clip Sector Twist
variable {D I : Type*} {Ω Λ : Type}

theorem price_average [Fintype D] [DecidableEq D]
    [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω} {ξ : Measure Λ}
    [IsProbabilityMeasure μ] [SFinite ξ] {L : Ω × Λ → Operator D} {b : ℝ}
    (hM : entrywise L) (hp : ∀ t, recordPrice ξ (fun x => L (t,x)) b) :
    recordPrice (μ.prod ξ) L b := by
  have hb : Integrable (fun _ => b) μ := integrable_const _
  have h := integrated_fresh (η:=ξ) (measurable_schmidt hM) (fun _ => schmidt_nonneg _) hb
    (fun t => (hp t).2)
  exact ⟨hM,h.1,by simpa using h.2⟩

variable [DecidableEq I]

theorem parity_pull (s : Finset I) (l : List I)
    (F : (I → ℂ) → Ω → Operator D) (x : I → ℂ) (f : Λ → Ω) :
    (fun ω => byParity s l F x (f ω)) = byParity s l (fun z ω => F z (f ω)) x := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [byParity,byParity,ih]
    rfl

variable [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω} {ξ : Measure Λ}
    [IsProbabilityMeasure μ] [SFinite ξ] {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]
    {l : List I} {R c : ℝ} {K : (I → ℂ) → Ω × Λ → Mat k}

def Conditional (ξ : Measure Λ) (l : List I) (K : (I → ℂ) → Ω × Λ → Mat k)
    (R c : ℝ) : Prop :=
  ∀ t : Ω, UniformApprox ξ l (fun y (x : Λ) => K y (t,x)) R c

theorem Conditional.single (hk : Conditional ξ l K R c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (he : ∀ y ∈ switches l, entrywise (K y))
    (X : Operator (Occ k × J)) :
    recordPrice (μ.prod ξ) (byParity s l (extension K X) 0)
      (polyCost s l R c * schmidtSum X) := by
  apply price_average
  · apply parity_entries
    intro y hy
    have hm := amp_entries (J:=J) (he y hy)
    unfold extension
    rw [mirror_switches hy]
    exact (hm.product (constant_entries X)).product hm.adjoint
  intro t
  rw [parity_pull s l (extension K X) 0 (fun x => (t,x))]
  exact (hk t).single s hr hl (fun y hy => (he y hy).precompose
    (measurable_const.prodMk measurable_id)) X

theorem Conditional.twin (hk : Conditional ξ l K R c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (he : ∀ y ∈ switches l, entrywise (K y))
    (X : Twin k J) :
    recordPrice (μ.prod ξ) (fun ω => applyTwin (byParity s l (bondPair J K) 0 ω) X)
      (polyCost s l R c * schmidtSum X) := by
  refine price_average ((switch_entries (l:=l) (K:=K) (J:=J) s he).twin (constant_entries X)) ?_
  intro t
  have hh (x : Λ) := congrFun (parity_pull s l (bondPair J K) 0 (fun x => (t,x))) x
  simp_rw [hh]
  exact (hk t).twin s hr hl (fun y hy => (he y hy).precompose
    (measurable_const.prodMk measurable_id)) X

end Monitoring.Bond