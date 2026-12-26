import BondChoices

/-! Exact labelled histories. Products retain only adjacent labels
that agree. Entries that vanish identically may be dropped before
constructing the component data. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset Twist Frame Clip Sector
open scoped Kronecker
variable {k : ℕ} {Ω J I H G C : Type*} [DecidableEq J] [Fintype J] [DecidableEq I]

theorem all_inputs (X : DoubleOp (Occ k × J)) :
    ∑ s : Occ k, X * sector J s = X := by
  ext i j
  simp only [Matrix.sum_apply,sector,mul_diagonal,mul_ite,mul_one,mul_zero]
  simp

theorem same_sector (s : Occ k) :
    sector J s * sector J s = sector J s := by
  ext i j
  rw [sector,diagonal_mul]
  split
  · exact one_mul _
  next h =>
    by_cases hi : i = j
    · subst j
      simp [h]
    simp [diagonal_apply_ne _ hi]

theorem incompatible (s t : Occ k) (hne : s ≠ t) :
    sector J s * sector J t = 0 := by
  ext i j
  rw [sector,sector,diagonal_mul]
  by_cases h : oddLabel i = s
  · by_cases hi : i = j
    · subst j
      simp [h,hne]
    simp [diagonal_apply_ne _ hi]
  simp [h]

structure Histories (J H : Type*) [DecidableEq J] [Fintype J] (K : Ω → Mat k) where
  S : Finset H
  up : H → Occ k
  down : H → Occ k
  map : H → Ω → DoubleOp (Occ k × J)
  recover : ∀ ω, pairOp J (K ω) = ∑ i ∈ S, sector J (up i) * map i ω * sector J (down i)

namespace Histories
variable {K L : Ω → Mat k}

def slab (J : Type*) [DecidableEq J] [Fintype J] (s : Finset I)
    (K : (I → ℂ) → Ω → Mat k) :
    Histories J ((Finset I × Finset I) × Occ k × Occ k) (K (activate s)) := by
  refine ⟨choices s ×ˢ (univ ×ˢ univ),fun i => i.2.1,fun i => i.2.2,
    fun i => byParity i.1.2 i.1.1.toList (bondPair J K) 0,?_⟩
  intro ω
  rw [sum_product]
  simp_rw [sum_product,all_inputs,all_sectors]
  exact (sum_choices s (bondPair J K) ω).symm

def compose (B : Histories J G L) (A : Histories J H K) :
    Histories J (G × H) (fun ω => L ω * K ω) := by
  refine ⟨(B.S ×ˢ A.S).filter (fun i => B.down i.1 = A.up i.2),
    fun i => B.up i.1,fun i => A.down i.2,
    fun i ω => B.map i.1 ω * sector J (B.down i.1) * A.map i.2 ω,?_⟩
  intro ω
  rw [pair_product,B.recover,A.recover,sum_filter,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : B.down i = A.up j
  · rw [if_pos he]
    simp only [Matrix.mul_assoc,he]
    rw [← Matrix.mul_assoc (sector J (A.up j)) (sector J (A.up j)),same_sector]
  rw [if_neg he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sector J (B.down i)) (sector J (A.up j)),
    incompatible _ _ he,zero_mul,mul_zero,mul_zero]

end Histories
end Monitoring.Bond