import BondExpansion

/-! Multiplication of the exact grouped exterior terms. Inconsistent
interface labels can always be reinserted because their matrix product
vanishes. The same applies to identically zero histories. -/
noncomputable section
namespace Monitoring.Bond.Histories
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {J H G Ω : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    {K L : Ω → Mat k} (B : Histories J G L) (A : Histories J H K)

def bucket (p : H → Prop) := A.S.filter p

def group (p : H → Prop) (ω : Ω) : DoubleOp (Occ k × J) :=
  ∑ i ∈ A.bucket p, A.term i ω

theorem group_live (p : H → Prop) (ω : Ω) :
    A.group p ω = ∑ i ∈ A.live with p i, A.term i ω := by
  symm
  refine sum_subset (filter_subset_filter _ (filter_subset _ _)) ?_
  intro i hi hn
  exact Classical.byContradiction fun he => hn (mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,ω,he⟩,(mem_filter.mp hi).2⟩)

theorem term_mul (i : G) (j : H) (ω : Ω) :
    B.term i ω * A.term j ω =
      if B.down i = A.up j then (B.compose A).term (i,j) ω else 0 := by
  unfold term
  by_cases he : B.down i = A.up j
  · rw [if_pos he]
    simp only [compose,Matrix.mul_assoc,he]
    rw [← Matrix.mul_assoc (sector J (A.up j)) (sector J (A.up j)),same_sector]
  rw [if_neg he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sector J (B.down i)) (sector J (A.up j)),
    incompatible _ _ he,zero_mul,mul_zero,mul_zero]

theorem group_compose (p : G → Prop) (q : H → Prop) (ω : Ω) :
    (B.compose A).group (fun i => p i.1 ∧ q i.2) ω = B.group p ω * A.group q ω := by
  have eq : (B.compose A).bucket (fun i => p i.1 ∧ q i.2) =
      ((B.bucket p) ×ˢ (A.bucket q)).filter (fun i => B.down i.1 = A.up i.2) := by
    ext i
    simp only [bucket,compose,mem_filter,mem_product]
    tauto
  unfold group
  refine (congrArg (fun s => ∑ i ∈ s, (B.compose A).term i ω) eq).trans ?_
  dsimp only
  rw [sum_filter,sum_product,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  exact (B.term_mul A i j ω).symm

end Monitoring.Bond.Histories
