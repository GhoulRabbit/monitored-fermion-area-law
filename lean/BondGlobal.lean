import BondPhysical
import BondColumnPrice

/-! Physical limiting instrument from independent layers. The only
two-copy price hypothesis concerns one full layer, with a deterministic
matrix input and specified local masks. The marked-family estimate
and the simultaneous choice of interface for every mark are conclusions. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {I Ω J C H P : Type*} [DecidableEq C] [DecidableEq I]
    [DecidableEq H] [DecidableEq P] [Fintype I] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {d : ℕ → ℕ} {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)} {paint : Fin (m+n) → Bool} {order : List (Fin (m+n))}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

variable {μ η : ℕ → ℕ → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j 0)] [∀ j m, SFinite (μ j m)] [∀ j m, SFinite (η j m)]

set_option maxHeartbeats 750000 in
theorem global_grid (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ (evolution A U N))
    (hc : ∀ j, Sector.complete ξ (evolution A U N j)) (hw : words ξ (evolution A U N))
    (hl : order.Nodup) (hall : order.toFinset = univ)
    (hf : ∀ j r i, Flip (atSite i) (fun e => decide (i ∈ ends e)) (U j r))
    (he : ∀ j r, r ≤ N → ∀ y, entrywise (U j r y))
    (hr : ∀ j r, r ≤ N → regionRule J ends (U j r))
    (hi : ∀ j, independentLayers (μ j) (η j) (U j) N)
    (hz : ∀ j, μ j (N+1) = ξ)
    (hp : ∀ j, layerPrice J ends (A j) (U j) N (η j) x h ν a)
    (rows : ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
      ∀ j, RowsData C I (Fin (m+n)) H P ends paint d m n (N+1) x h ν a ξ
        (fun ω => evolution A U N j ω * Y)) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends paint).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^d i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  obtain ⟨K,hk,hs⟩ := h0.limit hc
  have hconv := hs.in_measure (fun j => (hc j).1) hk.1
  refine ⟨K,hk,hs,hconv.normal hw.normal,?_⟩
  intro α hα Y hy
  let E := fun j => components J ends (A j) (U j) N order
  let W := fun j => columnData J (A j) N order (hf j)
  have rates := (Tile.board ends N).rates (feeds ends N) h2 hh hn ha hm
  let F := fun j => (W j).columns h2 rates
  have hR := radius_gt hh hn ha hm
  have costs (j : ℕ) (θ : ℝ) :
      (E j).prices (F j) ξ θ signedScale signedScale := by
    have hc' : Sector.complete (μ j (N+1)) (series (stage (A j) (U j)) N) := by
      rw [hz]
      exact hc j
    rw [← hz j]
    exact column_prices hR hall h2 (hf j) hc' (hp j) (he j) (hi j) (hr j) rates θ
  have hd : ∀ i ∈ range m, 0 ≤ signedDiscount^d i ∧ signedDiscount^d i ≤ 1 :=
    fun _ _ => ⟨pow_nonneg (by norm_num [signedDiscount]) _,
      pow_le_one₀ (by norm_num [signedDiscount]) (by norm_num [signedDiscount])⟩
  exact hconv.graph hk hc hw.normal E F hy hα hl hall signedScale_pos.le le_rfl le_rfl
    (fun j θ _ => costs j θ) hd (pow_nonneg (by norm_num [signedDiscount]) (N+1))
    (fun j => (rows Y hy j).bound ((hc j).1.product (constant_entries Y)) h2 hh hn ha hm)

end Monitoring.Bond
