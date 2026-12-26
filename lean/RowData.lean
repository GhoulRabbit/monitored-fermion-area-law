import RowExpansion
import RowCrossing
import RowParity

/-! All ordinary covariance rows from the same graph-supported gate
lists and physical record. Geometry, the common source ledger and the
expansion are produced here rather than postulated as row data. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Frame Clip Sector Covariance Components Frontier Search Search.Ports MeasureTheory
open scoped Classical
variable {I J Ω : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ}
    {ends : I → Occ (m+n)} {d : ℕ → ℕ} {A : ℕ → Finset I}
    {U : ℕ → (I → ℂ) → Ω → Mat (m+n)}
    [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}
    [IsProbabilityMeasure (ξ 0)] [∀ j, SFinite (ξ j)] [∀ j, SFinite (η j)]


private def ledger (ends : I → Occ (m+n)) (s : Finset (Key N (m+n) I))
    (P : Key N (m+n) I → Finset (Tile ends N) × Fin (m+n))
    (hs : ∀ c ∈ s, Describes ends c (P c)) :
    Occupied (ports ends N) s :=
  ⟨fun c => (P c).1, fun c hc => (hs c hc).complete,
    fun _ hc _ hd he => (hs _ hc).unique (hs _ hd) he⟩

private def assemble (hd : Distances m n ends d)
    (hg : ∀ j, gates ends (U j))
    {Y : Matrix (Occ (m+n)) J ℂ} {μ : Measure Ω}
    (P : Key N (m+n) I → Finset (Tile ends N) × Fin (m+n))
    (hs : ∀ c ∈ catalog ends A U N, Describes ends c (P c))
    (cost : ∀ c ∈ catalog ends A U N, recordPrice μ (output ends A U Y c)
      (∏ b ∈ (P c).1, localCharge Tile.used Tile.odd x h ν a b)) :
    RowsData (Key N (m+n) I) I (Fin (m+n)) (Tile ends N) (Port N (m+n))
      ends (paint m n) d m n (N+1) x h ν a μ
      (fun ω => series (stage A U) N ω * Y) := by
  let s := catalog ends A U N
  have hc : ∀ c ∈ crossers m n s, Describes ends c (P c) :=
    fun c h => hs c (mem_filter.mp h).1
  have ht : ∀ i : Fin m, ∀ c ∈ singles s i, Describes ends c (P c) :=
    fun _ c h => hs c (mem_filter.mp h).1
  let D := ledger ends _ P hc
  have hD : ∀ c ∈ crossers m n s, ∃ i, Describes ends c (D.parts c, i) :=
    fun c h => ⟨(P c).2, hc c h⟩
  refine ⟨ports ends N, Tile.used, Tile.odd, Tile.up, board ends N, board_feeds ends N,
    crossers m n s, D, closed hD, source m, separation hD hd,
    singles s, fun i => ledger ends _ P (ht i), ?_, ?_,
    fun _ h => has_source h, no_overlap s, fun _ => output ends A U Y,
    fun i => expand μ ends A U N Y i, ?_, ?_⟩
  · intro i c h
    obtain ⟨hs', hx⟩ := mem_filter.mp h
    obtain ⟨g, hl, hm⟩ := mem_catalog.mp hs'
    exact cover_length (hs c hs') (singleton_reaches hg hl hm hx)
  · intro i
    refine ⟨(crown N (i.castAdd n), true), ?_⟩
    intro c h
    have hx : i.castAdd n ∈ tip c := by rw [(mem_filter.mp h).2]; exact mem_singleton_self _
    exact tip_port (ht i c h) hx
  · intro i c h
    exact cost c (mem_filter.mp h).1
  intro i c h _
  exact cost c (mem_filter.mp h).1

def rows (hR : 1 < reduced x) (hd : Distances m n ends d)
    (hg : ∀ j, gates ends (U j)) (he : ∀ j ≤ N, ∀ y, entrywise (U j y))
    (hi : independentLayers ξ η U N) (hp : layerPrice ends A U N η x h ν a)
    {Y : Matrix (Occ (m+n)) J ℂ} (hY : probabilityWeight Y = 1) :
    RowsData (Key N (m+n) I) I (Fin (m+n)) (Tile ends N) (Port N (m+n))
      ends (paint m n) d m n (N+1) x h ν a (ξ (N+1))
      (fun ω => series (stage A U) N ω * Y) := by
  refine assemble (Y:=Y) (A:=A) (N:=N) hd hg (decode ends) ?_ ?_
  · exact fun _ hc => describes (fun j => (hg j).flip) hc
  intro c h
  obtain ⟨g, hl, hm⟩ := mem_catalog.mp h
  exact component_price hR hp hl hm he hi hY

end Monitoring.Bond.Row
