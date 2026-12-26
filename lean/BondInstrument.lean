import SearchColumns

/-! A single theorem for a limiting finite chain or graph. Its
decomposition assumptions are the physical row sum and the marked
two-copy layer schedule, both with the actual local block prices. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components

variable {C E V H P Ω J G : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq V]
    [DecidableEq H] [DecidableEq P] [Fintype E] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {ends : E → Finset V} {paint : V → Bool} {d : ℕ → ℕ}
    {k m n M : ℕ} {x h ν a : ℝ} {ξ : Measure Ω}
    {l : List (Fin k)} {K : Ω → Mat k}

def routed (R : Twist.Expansion C G J K l)
    (D : ColumnData H P ends k M R.L.toFinset) (ξ : Measure Ω) (x h ν a : ℝ)
    (h2 : ∀ e, (ends e).card ≤ 2) : Prop :=
  ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
    ∀ t ∈ supported R.L R.S R.p, t.Nonempty →
      Schedule J R.L (fun c => (D.visit h2 c).odd (D.visit h2 c).narrow)
        ξ (R.exterior (Twist.join X Y) t) R.R t
        (∏ c ∈ t, ∏ i ∈ D.D.parts c, localCharge D.edge D.sig x h ν a i)

omit [Fintype E] in
theorem routed.layers {R : Twist.Expansion C G J K l}
    {D : ColumnData H P ends k M R.L.toFinset} {h2 : ∀ e, (ends e).card ≤ 2}
    (hR : routed R D ξ x h ν a h2)
    (hp : Rates D.A (Frontier.tariff D.edge D.sig x h ν a)) :
    R.layers (D.columns h2 hp) ξ signedScale signedScale := by
  intro X Y hx hy t ht hn
  have hs := mem_powerset.mp (supported_subset _ _ _ ht)
  rw [prod_congr rfl (fun c hc => D.bill h2 hp c (hs hc))]
  exact hR X Y hx hy t ht hn

variable {C' H' P' : Type*} [DecidableEq C'] [DecidableEq H'] [DecidableEq P']
    [Fintype H'] [Inhabited H'] {Z : ℕ → Ω → Mat (m+n)} {order : List (Fin (m+n))}

theorem instrument (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ Z) (hc : ∀ j, Sector.complete ξ (Z j)) (hw : words ξ Z)
    (R : ∀ j, Twist.Expansion C G J (Z j) order)
    (D : ∀ j, ColumnData H P ends (m+n) M (R j).L.toFinset)
    (hl : order.Nodup) (hall : order.toFinset = univ)
    (layers : ∀ j, routed (R j) (D j) ξ x h ν a h2)
    (rows : ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
      ∀ j, RowsData C' E V H' P' ends paint d m n M x h ν a ξ (fun ω => Z j ω * Y)) :
    ∃ U : Ω → Mat (m+n), Sector.complete ξ U ∧ strong ξ Z U ∧
      (∀ᵐ ω ∂ξ, rowsOf (U ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-(M:ℝ)*signedScale/6)
        let b := (boundaryEdges ends paint).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (U ω) Y ∂bornMeasure ξ (fun ω => U ω * Y)) ≤
          coefficient β * graphBound (range m) (exponent β) (signedDiscount^M) b
            (fun i => signedDiscount^d i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  obtain ⟨U,hu,hs⟩ := h0.limit hc
  have hz := fun j => (hc j).1
  have hconv := hs.in_measure hz hu.1
  refine ⟨U,hu,hs,hconv.normal hw.normal,?_⟩
  intro α hp Y hy
  have hr := fun j => (D j).S.rates (D j).feeds h2 hh hn ha hm
  let F := fun j => (D j).columns h2 (hr j)
  have hd : ∀ i ∈ range m, 0 ≤ signedDiscount^d i ∧ signedDiscount^d i ≤ 1 :=
    fun _ _ => ⟨pow_nonneg (by norm_num [signedDiscount]) _,
      pow_le_one₀ (by norm_num [signedDiscount]) (by norm_num [signedDiscount])⟩
  exact hconv.graph hu hc hw.normal R F hy hp hl hall signedScale_pos.le le_rfl le_rfl
    (fun j θ _ => (R j).of_layers (F j) (hc j) ((layers j).layers (hr j)) θ)
    hd (pow_nonneg (by norm_num [signedDiscount]) M)
    (fun j => (rows Y hy j).bound ((hc j).1.product (constant_entries Y)) h2 hh hn ha hm)

end Monitoring.Frontier