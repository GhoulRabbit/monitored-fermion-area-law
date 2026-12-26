import BondPriced

/-! All marked-family prices at the actual narrowest cuts, with
only single-layer bounds at deterministic inputs supplied. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Search Search.Ports Approximation
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {l : List (Fin k)} [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}
    [IsProbabilityMeasure (ξ 0)] [∀ m, SFinite (ξ m)] [∀ m, SFinite (η m)]
    [NeZero k] {x h ν a : ℝ}

omit [NeZero k] [DecidableEq I] in
theorem radius_gt (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a) :
    1 < reduced x := by
  rcases hm with ⟨Δ,rfl,hΔ,_,hr⟩ | ⟨rfl,_,hr⟩
  · exact (adjusted_graph hΔ hh hn ha hr).1
  exact (adjusted_chain hh hn ha hr).1

set_option maxHeartbeats 650000 in
theorem column_prices (hR : 1 < reduced x) (hall : l.toFinset = univ)
    (h2 : ∀ e, (ends e).card ≤ 2)
    (hf : ∀ m i, Flip (atSite i) (fun e => decide (i ∈ ends e)) (U m))
    (hk : Sector.complete (ξ (n+1)) (series (stage A U) n))
    (hp : layerPrice J ends A U n η x h ν a)
    (he : ∀ m ≤ n, ∀ y, entrywise (U m y)) (hi : independentLayers ξ η U n)
    (hr : ∀ m ≤ n, regionRule J ends (U m))
    (rates : Rates (ports ends n) (Frontier.tariff Tile.used Tile.odd x h ν a))
    (θ : ℝ) :
    (components J ends A U n l).prices
      ((columnData J A n l hf).columns h2 rates) (ξ (n+1)) θ signedScale signedScale := by
  let E := components J ends A U n l
  let W := columnData J A n l hf
  let F := W.columns h2 rates
  apply E.prices_nonempty F hk
  intro X Y hx hy t ht hn
  have hs := mem_powerset.mp (supported_subset _ _ _ ht)
  obtain ⟨g,hg,htg⟩ := family_iff.mp ht
  have hj := tape_joined ((tape J A U n).survive hg).1
  let q : Key n k I → Fin (n+1+1) := fun c => (W.visit h2 c).narrow
  have he' : E.exterior (Twist.join X Y) t =
      fun ω => applyTwin (series (restricted J ends A U t g) n ω) (Twist.join X Y) :=
    funext (exterior_product hg htg _)
  have hc (c) (hm : c ∈ t) : F.thinnest c = cutOf c (q c) := by
    have hb := list_describes (A:=A) (J:=J) (n:=n) (l:=l) hf (hs hm)
    change (if Describes ends c (decode ends c) then cutOf c (q c) else ∅) = _
    rw [if_pos hb]
  have heR : E.R = finalSites univ := congrArg finalSites hall
  rw [E.mark_exterior,F.split_price,he',heR,
    prod_congr (s₂:=t) rfl (fun c hc' => congrArg (markFactor θ) (hc c hc')),
    prod_congr (s₂:=t) rfl (fun c hc' => W.bill h2 rates c (hs hc'))]
  rw [hall] at htg
  exact price_bundle hR hj htg hp hg hn he hi hr E.L E.hL hs q θ (Twist.join X Y)
    (join_unit hx hy).le

end Monitoring.Bond
