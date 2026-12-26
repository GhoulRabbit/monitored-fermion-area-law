import BondApprox

/-! A non-isolated block of a partially labelled schedule. Every
assumption about the limiting matrix is confined to Boolean bond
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
theorem Schedule.physical_block (p : Schedule J L cut ξ Z S u b) (D r s : Occ k)
    (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hc : ∀ c ∈ t, R c = cut c)
    (ho : ∀ c ∈ t, ∃ T, R c = exposed D r T ∧
      (∀ ω, oddOn (T \ D) (Z ω)) ∧
      ∀ F ⊆ l.toFinset, ∀ y, ∀ j ∈ T, j ∉ D →
        Commute (siteG J j) (bondPair J K (activate F) y))
    (hρ : 1 < ρ) (hl : l.Nodup) (hk : Approx η l K h ν τ)
    (he : ∀ F ⊆ l.toFinset, entrywise (K (activate F)))
    (transport : ∀ c ∈ u, ∃ T, R c = exposed D r T ∧ S c = exposed D s T ∧
      ∀ F ⊆ l.toFinset, ∀ y, Commute (regionG J T) (bondPair J K (activate F) y)) :
    Schedule J L cut (ξ.prod η)
      (fun q => applyTwin (through D r s (mixed l (bondPair J K) 0 q.2)) (Z q.1))
      R (t ∪ u) (Monitoring.price ρ h ν τ ^ l.length * b) := by
  refine Schedule.partial_block (A:=mixed l (bondPair J K) 0) p D r s ht hd hc ?_
    (pow_nonneg (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hρ.le)) _)
    (boolean_entries hl he) (fun X _ => hk.price hρ hl he X) ?_
  · intro c hct
    obtain ⟨T,e,hd',hT⟩ := ho c hct
    exact ⟨T,e,hd',fun y j hj he' =>
      boolean_commute hl (fun F hF => hT F hF y j hj he')⟩
  · intro c hcu
    obtain ⟨T,e,e',hT⟩ := transport c hcu
    exact ⟨T,e,e',fun y => boolean_commute hl (fun F hF => hT F hF y)⟩

end Monitoring.Twist