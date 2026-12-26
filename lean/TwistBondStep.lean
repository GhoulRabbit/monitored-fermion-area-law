import TwistBond

/-! Passing the integrated difference estimate to a partially labelled
block of a schedule, including the old and the newly inserted marks. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset Bond Frame Clip Sector
open scoped Kronecker
universe v
variable {I A : Type*} [DecidableEq I] {Λ : Type v} [MeasurableSpace Λ]
  {F : (I → ℂ) → Λ → Operator A}

theorem mixed_entries (l : List I) (x : I → ℂ)
    (h : ∀ z, entrywise (F z)) :
    entrywise (mixed l F x) := by
  induction l generalizing F with
  | nil => exact h _
  | cons i l ih =>
    rw [mixed]
    apply ih
    intro z a b
    exact (h _ a b).sub (h _ a b)

variable [Fintype A]

omit [MeasurableSpace Λ] in
theorem mixed_commute (l : List I) (x : I → ℂ) {P : Operator A} {y : Λ}
    (h : ∀ z, Commute P (F z y)) :
    Commute P (mixed l F x y) := by
  induction l generalizing F with
  | nil => exact h _
  | cons i l ih =>
    rw [mixed]
    apply ih
    intro z
    exact (h _).sub_right (h _)

variable {k : ℕ} {C J : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]
    {Ω : Type v} [MeasurableSpace Ω] {ξ : Measure Ω} {η : Measure Λ}
    [SFinite ξ] [SFinite η] {Z : Ω → Twin k J}
    {R S cut : C → Occ k} {L : List C} {t u : Finset C} {b ρ h ν τ : ℝ}
    {K : (I → ℂ) → Λ → Mat k} {x : I → ℂ} {l : List I}

set_option maxHeartbeats 600000 in
theorem Schedule.bond_block (p : Schedule J L cut ξ Z S u b) (D r s : Occ k)
    (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hc : ∀ c ∈ t, R c = cut c) (ho : ∀ c ∈ t, ∃ T, R c = exposed D r T ∧
      (∀ ω, oddOn (T \ D) (Z ω)) ∧
      ∀ z y, ∀ j ∈ T, j ∉ D → Commute (siteG J j) (bondPair J K z y))
    (hρ : 1 < ρ) (hl : l.Nodup) (hr : regular η ρ l K)
    (he : ∀ z, entrywise (K z))
    (hb : ∀ z : I → ℂ, (∀ i ∈ l, ‖z i‖ = ρ) → (∀ i ∉ l, z i = x i) →
      vectorBound η (K z) (Real.exp ((2*ρ*h+2*ρ^2*ν)*τ) ^ l.length))
    (transport : ∀ c ∈ u, ∃ T, R c = exposed D r T ∧ S c = exposed D s T ∧
      ∀ z y, Commute (regionG J T) (bondPair J K z y)) :
    Schedule J L cut (ξ.prod η)
      (fun q => applyTwin (through D r s (mixed l (bondPair J K) x q.2)) (Z q.1))
      R (t ∪ u) (Monitoring.price ρ h ν τ ^ l.length * b) := by
  refine Schedule.partial_block (A:=mixed l (bondPair J K) x) p D r s ht hd hc ?_
    (pow_nonneg (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hρ.le)) _)
    (mixed_entries l x ?_) (fun X _ => bond_price hρ hl hr hb X) ?_
  · intro c hct
    obtain ⟨T,e,hd',hT⟩ := ho c hct
    exact ⟨T,e,hd',fun y j hj he' => mixed_commute l x (fun z => hT z y j hj he')⟩
  · intro z i j
    simp only [bondPair,pairOp,onFirst,kronecker_apply]
    exact ((he z _ _).mul measurable_const).mul ((he z _ _).mul measurable_const)
  · intro c hcu
    obtain ⟨T,e,e',hT⟩ := transport c hcu
    exact ⟨T,e,e',fun y => mixed_commute l x (fun z => hT z y)⟩

end Monitoring.Twist
