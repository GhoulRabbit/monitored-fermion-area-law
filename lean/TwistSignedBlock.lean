import BondParityLimit

/-! A non-isolated block of a partially labelled schedule. Every
assumption about the limiting matrix is confined to signed bond
configurations. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset Bond Frame Clip Sector
variable {I C J : Type*} [DecidableEq I] [DecidableEq C] [DecidableEq J] [Fintype J]
    {k : ℕ} {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η] {Z : Ω → Twin k J}
    {R S cut : C → Occ k} {L : List C} {t u : Finset C} {b ρ h ν τ : ℝ}
    {K : (I → ℂ) → Λ → Mat k} {l : List I}

set_option maxHeartbeats 600000 in
theorem Schedule.signed_block (σ : Finset I) (p : Schedule J L cut ξ Z S u b) (D r s : Occ k)
    (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hc : ∀ c ∈ t, R c = cut c)
    (ho : ∀ c ∈ t, ∃ T, R c = exposed D r T ∧
      (∀ ω, oddOn (T \ D) (Z ω)) ∧
      ∀ F ∈ switches l, ∀ y, ∀ j ∈ T, j ∉ D →
        Commute (siteG J j) (bondPair J K F y))
    (hρ : 1 < ρ) (hl : l.Nodup) (hk : SwitchApprox η l K h ν τ)
    (he : ∀ F ∈ switches l, entrywise (K F))
    (transport : ∀ c ∈ u, ∃ T, R c = exposed D r T ∧ S c = exposed D s T ∧
      ∀ F ∈ switches l, ∀ y, Commute (regionG J T) (bondPair J K F y)) :
    Schedule J L cut (ξ.prod η)
      (fun q => applyTwin (through D r s (byParity σ l (bondPair J K) 0 q.2)) (Z q.1))
      R (t ∪ u) (parityCost σ l ρ h ν τ * b) := by
  refine Schedule.partial_block (A:=byParity σ l (bondPair J K) 0) p D r s ht hd hc ?_
    (parityCost_nonneg σ l hρ)
    (switch_entries σ he) (fun X _ => hk.twin σ hρ hl he X) ?_
  · intro c hct
    obtain ⟨T,e,hd',hT⟩ := ho c hct
    exact ⟨T,e,hd',fun y j hj he' =>
      parity_commute σ (fun F hF => hT F hF y j hj he')⟩
  · intro c hcu
    obtain ⟨T,e,e',hT⟩ := transport c hcu
    exact ⟨T,e,e',fun y => parity_commute σ (fun F hF => hT F hF y)⟩

end Monitoring.Twist