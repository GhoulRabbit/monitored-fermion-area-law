import SearchProduct
import TwistGraph

/-! A concrete input to the limiting entropy argument. Each original
matrix term carries only the product of its single-block prices.
The global boundary bill and the horizontal and temporal powers
are conclusions. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Components Matrix MeasureTheory Frame Clip Sector Covariance

structure RowsData (C E V H P : Type*) [DecidableEq E] [DecidableEq V] [DecidableEq H]
    [DecidableEq P] [DecidableEq C] {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (ends : E → Finset V) (paint : V → Bool) (d : ℕ → ℕ)
    (m n M : ℕ) (x h ν a : ℝ) (ξ : Measure Ω)
    (Z : Ω → Matrix (Occ (m+n)) J ℂ) where
  A : Ports H P
  edge : H → Finset E
  sig : H → Finset E
  mask : H → Finset V
  S : Blocks ends edge sig mask
  feeds : S.feeds A
  s : Finset C
  D : Occupied A s
  closed : Closed S D M paint
  src : C → ℕ
  sep : Separation S D (fun c => d (src c))
  top : Fin m → Finset C
  T : ∀ i, Occupied A (top i)
  long : ∀ i, ∀ c ∈ top i, M ≤ ((T i).parts c).card
  start : ∀ i, ∃ j, ∀ c ∈ top i, ∃ b ∈ (T i).parts c, j ∈ A.gives b
  source : ∀ c ∈ s, src c ∈ range m
  split : ∀ i, Disjoint (top i) s
  Y : Mode m → C → Ω → Mat (m+n)
  row : ∀ i : Mode m, rowExpansion ξ Z i (top i.1 ∪ s.filter (fun c => src c = i.1.val)) (Y i)
  open_cost : ∀ i : Mode m, ∀ c ∈ top i.1, recordPrice ξ (Y i c)
      (∏ k ∈ (T i.1).parts c, localCharge edge sig x h ν a k)
  closed_cost : ∀ i : Mode m, ∀ c ∈ s, src c = i.1.val →
      recordPrice ξ (Y i c) (∏ k ∈ D.parts c, localCharge edge sig x h ν a k)

variable {C E V H P Ω J : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq V]
    [DecidableEq H] [DecidableEq P] [Fintype E] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype J]
    {ends : E → Finset V} {paint : V → Bool} {d : ℕ → ℕ}
    {m n M Δ : ℕ} {x h ν a : ℝ} {ξ : Measure Ω}
    {Z : Ω → Matrix (Occ (m+n)) J ℂ}

def Threshold (ends : E → Finset V) (x h ν a : ℝ) : Prop :=
  (∃ Δ : ℕ, x = 16*Δ ∧ 1 ≤ Δ ∧ (∀ v, (incident ends v).card ≤ Δ) ∧
    32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a) ∨
  (x = 105/4 ∧ (∀ v, (incident ends v).card ≤ 2) ∧ (105/2)*h+(11025/8)*ν ≤ a)

theorem RowsData.bound (R : RowsData C E V H P ends paint d m n M x h ν a ξ Z)
    (hz : entrywise Z) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a) :
    chargedRows ξ Z (fun i => (20/21:ℝ)^d i) ((20/21:ℝ)^M)
      ((boundaryEdges ends paint).card * (1449/100)) := by
  rcases hm with ⟨Δ,rfl,hΔ,hg,hm⟩ | ⟨rfl,hg,hm⟩
  · have g := R.S.graph R.feeds h2 hg hΔ hh hn ha hm
    exact signed_rows (edge:=R.edge) hz (Rates.of_graph g) R.D R.src R.top R.T R.long
      R.start R.source R.split (R.closed.graph_charge R.sep R.feeds h2 hg hΔ hh hn ha hm)
      R.Y R.row R.open_cost R.closed_cost
  have g := R.S.chain R.feeds h2 hg hh hn ha hm
  exact signed_rows (edge:=R.edge) hz (Rates.of_chain g) R.D R.src R.top R.T R.long
    R.start R.source R.split (R.closed.chain_charge R.sep R.feeds h2 hg hh hn ha hm)
    R.Y R.row R.open_cost R.closed_cost

end Monitoring.Frontier