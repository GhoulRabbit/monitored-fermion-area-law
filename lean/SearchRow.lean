import SearchGeometry
import SearchOccupied
import RawSpatial

/-! Local block data imply the spatial hypothesis for physical rows.
Only a terminal witness is required. A witness in the opposite half
forces enough occupied bonds. A witness at the first slice forces
enough occupied blocks. -/
noncomputable section
namespace Monitoring.Search.Ports
open Frame Clip Sector Finset Matrix MeasureTheory Components
variable {C H P Ω E : Type*} [DecidableEq H] [DecidableEq P] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype E]
    {A : Ports H P} {p : H → ℝ} {s : Finset C} {m n M : ℕ}
    {ξ : Measure Ω} {Z : Ω → Matrix (Occ (m+n)) E ℂ} {i : Mode m} {q z : ℝ}

structure Cut (D : Occupied A s) (k : H → ℕ) (m M L : ℕ) where
  port : P
  sites : H → Finset ℕ
  time : H → ℕ
  localData : ∀ c ∈ s, Geometry A (D.parts c) k sites time
  initial : ∀ c ∈ s, ∃ x ∈ D.parts c, port ∈ A.gives x ∧ L ∈ sites x ∧ time x ≤ 1
  final : ∀ c ∈ s, (∃ x ∈ D.parts c, ∃ j ∈ sites x, m ≤ j) ∨
    ∃ x ∈ D.parts c, M ≤ time x

theorem Occupied.row (D : Occupied A s) (h : Rates A p)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hq' : q ≤ 1) (k : H → ℕ) (g : Cut D k m M i.1.val)
    (Y : C → Ω → Mat (m+n)) (e : rowExpansion ξ Z i s Y)
    (hy : ∀ c ∈ s, recordPrice ξ (Y c) (∏ x ∈ D.parts c, p x*(z^k x*q))) :
    spatial C H ξ Z z q (q^M) i := by
  let r := D.rooted h g.port (fun c hc => by
    obtain ⟨x,hx,hj,_⟩ := g.initial c hc
    exact ⟨x,hx,hj⟩)
  refine ⟨r.records (m:=D.parts) (p:=p) (Y:=Y) hz hq zero_le_one k
    (fun c hc => by rw [mul_one]; exact hy c hc), e, ?_⟩
  intro c hc
  change c ∈ s at hc
  change m - i.1.val ≤ ∑ x ∈ D.parts c, k x ∨ q^(D.parts c).card ≤ q^M
  obtain ⟨x,hx,_,hs,ht⟩ := g.initial c hc
  rcases g.final c hc with he|he
  · exact Or.inl ((g.localData c hc).space (D.good c hc) hx hs he)
  exact Or.inr (pow_le_pow_of_le_one hq hq' ((g.localData c hc).time (D.good c hc) hx ht he))

end Monitoring.Search.Ports