import BondFibre
import BondLocalFaces
import TwistPartial

/-! Recordwise exterior summation on one whole slab. The calculation
keeps the exact signed support at all touched bonds and the exact
parities at both faces. The remaining vertical labels sum to identities
and all untouched bonds return to their physical amplitude. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
variable {I J Ω : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}

def reserved (E : Finset I) (D : Occ k) (u i : Face k I) : Prop :=
  (i.1.1 ∩ E = u.1.1 ∩ E ∧ i.1.2 ∩ E = u.1.2 ∩ E) ∧
  agrees D u.2.1 i.2.1 ∧ agrees D u.2.2 i.2.2

instance (E : Finset I) (D : Occ k) (u i : Face k I) : Decidable (reserved E D u i) := by
  unfold reserved
  infer_instance

def slice (J : Type*) [DecidableEq J] [Fintype J]
    (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k) (ω : Ω) : DoubleOp (Occ k × J) :=
  through D u.2.1 u.2.2 (byParity (u.1.2 ∩ E) (u.1.1 ∩ E).toList
      (fun x => bondPair J U (exterior (A \ E) x)) 0 ω)

theorem slab_exterior (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k)
    (hu : u ∈ (Histories.slab J A U).S) (ω : Ω) :
    (∑ i ∈ (Histories.slab J A U).S with reserved E D u i,
        (Histories.slab J A U).term i ω) = slice J A E D u U ω := by
  obtain ⟨he,hs⟩ := mem_choices.mp (mem_product.mp hu).1
  have eq : (Histories.slab J A U).S.filter (reserved E D u) =
      ((choices A).filter fun i => i.1 ∩ E = u.1.1 ∩ E ∧ i.2 ∩ E = u.1.2 ∩ E) ×ˢ
        ((univ.filter (agrees D u.2.1)) ×ˢ (univ.filter (agrees D u.2.2))) := by
    ext i
    simp [Histories.slab,reserved,and_assoc]
  rw [eq,sum_product]
  unfold slice through
  rw [← fixed_edges E he hs (bondPair J U) ω,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,← mask_sum,← mask_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  rfl

end Monitoring.Bond
