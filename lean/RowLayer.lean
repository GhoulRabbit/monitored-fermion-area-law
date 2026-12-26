import RowTape
import BondPriced

/-! Exact partial projections for the ordinary instrument.
Outside edges return to one, and untouched labels are summed out. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier
open scoped Classical
variable {I Ω : Type*} [DecidableEq I] {k n : ℕ}

def slice
    (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k) (ω : Ω) : Kernel k :=
  through D u.2.1 u.2.2 (byParity (u.1.2 ∩ E) (u.1.1 ∩ E).toList
      (fun x => rowPair U (exterior (A \ E) x)) 0 ω)

theorem slab_exterior (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k)
    (hu : u ∈ (Ledger.slab A U).S) (ω : Ω) :
    (∑ i ∈ (Ledger.slab A U).S with reserved E D u i,
        (Ledger.slab A U).term i ω) = slice A E D u U ω := by
  obtain ⟨he,hs⟩ := mem_choices.mp (mem_product.mp hu).1
  have eq : (Ledger.slab A U).S.filter (reserved E D u) =
      ((choices A).filter fun i => i.1 ∩ E = u.1.1 ∩ E ∧ i.2 ∩ E = u.1.2 ∩ E) ×ˢ
        ((univ.filter (agrees D u.2.1)) ×ˢ (univ.filter (agrees D u.2.2))) := by
    ext i
    simp [Ledger.slab,reserved,and_assoc]
  rw [eq,sum_product]
  unfold slice through
  rw [← fixed_edges E he hs (rowPair U) ω,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,← mask_sum,← mask_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  rfl

variable [Fintype I] {ends : I → Occ k} {A : ℕ → Finset I}
    {U : ℕ → (I → ℂ) → Ω → Mat k} {g : Tape k I n} {c : Key n k I}
    [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}

def restricted (ends : I → Occ k) (A : ℕ → Finset I)
    (U : ℕ → (I → ℂ) → Ω → Mat k) (c : Key n k I) (g : Tape k I n) (j : ℕ) :=
  slice (A j) (touched ends (sites c.1 j)) (sites c.1 j) (read n g j) (U j)

def layerPrice [NeZero k] (ends : I → Occ k) (A : ℕ → Finset I)
    (U : ℕ → (I → ℂ) → Ω → Mat k) (n : ℕ) (η : ℕ → Measure Ω) (x h ν a : ℝ) : Prop :=
  ∀ g ∈ (tape A U n).live, ∀ c ∈ marks ends univ g, ∀ m ≤ n, ∀ X : Twin k Unit,
    recordPrice (η m) (fun ω => applyTwin (restricted ends A U c g m ω) X)
      (layerCharge ends x h ν a {c} m * schmidtSum X)

omit [Fintype I] in
theorem slice_price {U : (I → ℂ) → Ω → Mat k} {A E : Finset I} {D : Occ k}
    {u : Face k I} {μ : Measure Ω} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ Y : Twin k Unit, oddOn (D ∩ u.2.2) Y →
      recordPrice μ (byParity (u.1.2 ∩ E) (u.1.1 ∩ E).toList
        (extension (fun y => U (exterior (A \ E) y)) Y) 0) (b * schmidtSum Y))
    (X : Twin k Unit) :
    recordPrice μ (fun ω => applyTwin (slice A E D u U ω) X) (b * schmidtSum X) := by
  unfold slice
  apply through_price _ _ _ hb
  intro Y ho
  rw [apply_parity]
  exact hp Y ho

end Monitoring.Bond.Row
