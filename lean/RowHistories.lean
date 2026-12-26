import RowPair

/-! Resolve both input and output labels before multiplying ordinary
density-matrix kernels. Unmatched labels give zero products. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {k : ℕ} {Ω I H G : Type*} [DecidableEq I]

structure Ledger (H : Type*) (K : Ω → Mat k) where
  S : Finset H
  up : H → Occ k
  down : H → Occ k
  map : H → Ω → Kernel k
  recover : ∀ ω, pair (K ω) (K ω) = ∑ i ∈ S, sector Unit (up i) * map i ω * sector Unit (down i)

namespace Ledger
variable {K L : Ω → Mat k}

def slab (s : Finset I)
    (K : (I → ℂ) → Ω → Mat k) :
    Ledger ((Finset I × Finset I) × Occ k × Occ k) (K (activate s)) := by
  refine ⟨choices s ×ˢ (univ ×ˢ univ),fun i => i.2.1,fun i => i.2.2,
    fun i => byParity i.1.2 i.1.1.toList (rowPair K) 0,?_⟩
  intro ω
  rw [sum_product]
  simp_rw [sum_product,all_inputs,all_sectors]
  simpa only [rowPair, mirror_activate] using (sum_choices s (rowPair K) ω).symm

def compose (B : Ledger G L) (A : Ledger H K) :
    Ledger (G × H) (fun ω => L ω * K ω) := by
  refine ⟨(B.S ×ˢ A.S).filter (fun i => B.down i.1 = A.up i.2),
    fun i => B.up i.1,fun i => A.down i.2,
    fun i ω => B.map i.1 ω * sector Unit (B.down i.1) * A.map i.2 ω,?_⟩
  intro ω
  rw [pair_product,B.recover,A.recover,sum_filter,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : B.down i = A.up j
  · rw [if_pos he]
    simp only [Matrix.mul_assoc,he]
    rw [← Matrix.mul_assoc (sector Unit (A.up j)) (sector Unit (A.up j)),same_sector]
  rw [if_neg he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sector Unit (B.down i)) (sector Unit (A.up j)),
    incompatible _ _ he,zero_mul,mul_zero,mul_zero]

variable {K : Ω → Mat k} (F : Ledger H K)

def term (i : H) (ω : Ω) :=
  sector Unit (F.up i) * F.map i ω * sector Unit (F.down i)

def live : Finset H := F.S.filter (fun i => ∃ ω, F.term i ω ≠ 0)

theorem survive {i : H} (h : i ∈ F.live) : i ∈ F.S ∧ ∃ ω, F.term i ω ≠ 0 :=
  mem_filter.mp h

theorem live_sum (ω : Ω) : pair (K ω) (K ω) = ∑ i ∈ F.live, F.term i ω := by
  rw [F.recover]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  exact Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hi,ω,he⟩)

variable {L : Ω → Mat k} (B : Ledger G L) (A : Ledger H K)

def bucket (p : H → Prop) := A.S.filter p

def group (p : H → Prop) (ω : Ω) : Kernel k :=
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
    rw [← Matrix.mul_assoc (sector Unit (A.up j)) (sector Unit (A.up j)),same_sector]
  rw [if_neg he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sector Unit (B.down i)) (sector Unit (A.up j)),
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

end Ledger
end Monitoring.Bond.Row
