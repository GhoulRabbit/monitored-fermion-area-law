import BondLimitSelection
import TwistFamilies

/-! A finite matrix expansion with no assumed reconstruction
identity. Every horizontal bond set, sign profile and interface
sector appears exactly once before zero terms are removed. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset Twist Frame Clip Sector
open scoped Kronecker
variable {I D Ω : Type*} [DecidableEq I]

def choices (s : Finset I) :=
  (s.powerset ×ˢ s.powerset).filter (fun t => t.2 ⊆ t.1)

theorem mem_choices {s t u : Finset I} :
    (t,u) ∈ choices s ↔ t ⊆ s ∧ u ⊆ t := by
  simp only [choices,mem_filter,mem_product,mem_powerset]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans h.1⟩,h.2⟩⟩

theorem sum_choices (s : Finset I) (F : (I → ℂ) → Ω → Operator D) (ω : Ω) :
    ∑ t ∈ choices s, byParity t.2 t.1.toList F 0 ω = F (activate s) ω := by
  rw [choices,sum_filter,sum_product,← recover F s ω]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter]
  have he : s.powerset.filter (fun u => u ⊆ t) = t.powerset := by
    ext u
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans (mem_powerset.mp ht),h⟩⟩
  rw [he]
  have h := congrFun (congrFun (byParity_total F (nodup_toList t)) (0 : I → ℂ)) ω
  simpa only [toList_toFinset,Finset.sum_apply] using h

variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem all_sectors (X : DoubleOp (Occ k × J)) :
    ∑ s : Occ k, sector J s * X = X := by
  ext i j
  simp only [Matrix.sum_apply,sector,diagonal_mul,ite_mul,one_mul,zero_mul]
  simp

theorem pair_product (A B : Mat k) : pairOp J (A*B) = pairOp J A * pairOp J B := by
  simp only [pairOp,onFirst,← mul_kronecker_mul,Matrix.mul_one]

end Monitoring.Bond