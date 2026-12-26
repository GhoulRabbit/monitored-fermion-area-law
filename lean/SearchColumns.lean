import SearchRowsData

/-! Build the two-copy columns from the same occupied blocks as
the row proof. No independent tree, width or unmarked-price bound
is required. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Twist Approximation
variable {C E V H P : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq V]
    [DecidableEq H] [DecidableEq P] [Fintype E] [Fintype H] [Inhabited H]
    {ends : E → Finset V} {k M : ℕ} {x h ν a : ℝ} {s : Finset C}
    {edge sig : H → Finset E} {mask : H → Finset V} {A : Ports H P}

def tariff (edge sig : H → Finset E) (x h ν a : ℝ) :=
  signedRate edge sig (adjusted x h ν a) (Real.exp (-a*(1/(2*a)))) (21/20) (reduced x)

omit [Inhabited H] [DecidableEq H] in
theorem Blocks.rates (S : Blocks ends edge sig mask) (hf : S.feeds A)
    (h2 : ∀ e, (ends e).card ≤ 2) (hh : 0 ≤ h) (hn : 0 ≤ ν)
    (ha : 0 < a) (hm : Threshold ends x h ν a) :
    Rates A (tariff edge sig x h ν a) := by
  rcases hm with ⟨Δ,rfl,hΔ,hg,hm⟩ | ⟨rfl,hg,hm⟩
  · exact Rates.of_graph (S.graph hf h2 hg hΔ hh hn ha hm)
  exact Rates.of_chain (S.chain hf h2 hg hh hn ha hm)

structure ColumnData (H P : Type*) [DecidableEq H] [DecidableEq P]
    (ends : E → Finset V) (k M : ℕ) (s : Finset C) where
  A : Ports H P
  edge : H → Finset E
  sig : H → Finset E
  mask : H → Finset V
  S : Blocks ends edge sig mask
  feeds : S.feeds A
  D : Occupied A s
  src : C → ℕ
  port : ℕ → P
  hit : ∀ c ∈ s, src c ∈ range k
  start : ∀ c ∈ s, ∃ i ∈ D.parts c, port (src c) ∈ A.gives i
  valid : ∀ c ∈ s, ∀ i ∈ D.parts c, S.level i < M
  index : V → Fin k
  odd : C → Fin (M+1) → Finset (Fin k)
  cover : ∀ c, ∀ j : Fin M, odd c j.castSucc ⊆
    ((D.parts c).filter (fun i => S.level i = j.val)).biUnion (fun i => (S.sites i).image index)

namespace ColumnData
variable (R : ColumnData H P ends k M s)

def visit (h2 : ∀ e, (ends e).card ≤ 2) (c : C) : Visits k M H where
  odd := R.odd c
  seen := fun j => (R.D.parts c).filter (fun i => R.S.level i = j.val)
  sites := fun _ i => (R.S.sites i).image R.index
  edges := fun _ i => (R.edge i).card
  covered := R.cover c
  size := fun _ i _ => by
    have hh := (R.S.attached i).size h2
    rw [card_singleton,add_comm] at hh
    exact card_image_le.trans hh

omit [Fintype H] [Inhabited H] [Fintype E] [DecidableEq C] in
theorem sum_sites (c : C) (hc : c ∈ s) (f : H → ℕ) :
    ∑ j : Fin M, ∑ i ∈ (R.D.parts c).filter (fun i => R.S.level i = j.val), f i =
    ∑ i ∈ R.D.parts c, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ (R.D.parts c).filter
    (fun i => R.S.level i = j), f i)]
  exact sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr (R.valid c hc i hi)) f

omit [Fintype H] [Inhabited H] [Fintype E] [DecidableEq C] in
theorem counts (h2 : ∀ e, (ends e).card ≤ 2) (c : C) (hc : c ∈ s) :
    (R.visit h2 c).horizontal = ∑ i ∈ R.D.parts c, (R.edge i).card ∧
    (R.visit h2 c).vertical = (R.D.parts c).card := by
  refine ⟨R.sum_sites c hc (fun i => (R.edge i).card),?_⟩
  simpa only [sum_const,nsmul_eq_mul,mul_one] using R.sum_sites c hc (fun _ => 1)

def columns (h2 : ∀ e, (ends e).card ≤ 2)
    (hp : Rates R.A (tariff R.edge R.sig x h ν a)) : Columns k M H H s :=
  R.D.columns hp (R.visit h2) R.src R.hit R.port R.start

omit [Fintype E] [DecidableEq C] in
theorem bill (h2 : ∀ e, (ends e).card ≤ 2) (hp : Rates R.A (tariff R.edge R.sig x h ν a))
    (c : C) (hc : c ∈ s) :
    (R.columns h2 hp).unmarked signedScale signedScale c =
      ∏ i ∈ R.D.parts c, localCharge R.edge R.sig x h ν a i := by
  change R.D.value (tariff R.edge R.sig x h ν a) c *
    (Real.exp (-signedScale)^(R.visit h2 c).horizontal *
     Real.exp (-signedScale)^(R.visit h2 c).vertical) =
    ∏ i ∈ R.D.parts c, tariff R.edge R.sig x h ν a i *
      ((20/21:ℝ)^(R.edge i).card * (20/21))
  rw [discounts_equal,← signedDiscount_eq,(R.counts h2 c hc).1,(R.counts h2 c hc).2]
  rfl

end ColumnData
end Monitoring.Frontier