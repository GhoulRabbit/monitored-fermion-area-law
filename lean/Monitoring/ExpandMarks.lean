import Monitoring.MarkTravel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Expanding a two-copy exponential over a labelled set of components. -/
noncomputable section
namespace Monitoring
open Matrix Finset
variable {C : Type*} [DecidableEq C] {D : Type*} [DecidableEq D] [Fintype D]

def chosenProduct (T : C → Operator D) (s : Finset C) : List C → Operator D
  | [] => 1
  | i :: l => if i ∈ s then T i * chosenProduct T s l else chosenProduct T s l

theorem chosen_insert (T : C → Operator D) (s : Finset C) {i : C}
    {l : List C} (hi : i ∉ l) :
    chosenProduct T (insert i s) l = chosenProduct T s l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [chosenProduct,chosenProduct,ih hi.2]
    simp [Ne.symm hi.1]

theorem chosen_sum (T : C → Operator D) {l : List C} (hl : l.Nodup) :
    (∑ t ∈ l.toFinset.powerset, chosenProduct T t l) =
    (l.map (fun i => 1 + T i)).prod := by
  induction l with
  | nil => simp [chosenProduct]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ l.toFinset := by simpa using hl.1
    rw [List.toFinset_cons,sum_powerset_insert hi,List.map_cons,List.prod_cons,← ih hl.2,
      Matrix.add_mul,Matrix.one_mul,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      rw [chosenProduct,if_neg (not_mem_mono (mem_powerset.mp hs) hi)]
    · apply Finset.sum_congr rfl
      intro s _
      rw [chosenProduct,if_pos (Finset.mem_insert_self _ _),chosen_insert T s hl.1]

variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem region_commute (R S : Occ k) : Commute (regionG J R) (regionG J S) := by
  unfold regionG
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact site_commute i j

theorem region_product (z : ℂ) (R : C → Occ k) {l : List C} (hl : l.Nodup) :
    (l.map (fun i => 1 + markedOp z (regionG J (R i)))).prod =
      NormedSpace.exp ℂ (z • ∑ i ∈ l.toFinset, regionG J (R i)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ l.toFinset := by simpa using hl.1
    have hh : Commute (regionG J (R i)) (∑ j ∈ l.toFinset, regionG J (R j)) :=
      by
        apply Commute.sum_right
        intro j _
        exact region_commute _ _
    rw [List.toFinset_cons,sum_insert hi,smul_add,Matrix.exp_add_of_commute ℂ _ _
      ((hh.smul_left z).smul_right z),List.map_cons,List.prod_cons,ih hl.2]
    rw [markedOp,add_comm (1 : DoubleOp (Occ k × J)),sub_add_cancel]

omit [DecidableEq C] [Fintype J] in
theorem region_partition (R : C → Occ k) (s : Finset C)
    (h : (s : Set C).PairwiseDisjoint R) :
    regionG J (s.biUnion R) = ∑ i ∈ s, regionG J (R i) := by
  unfold regionG
  exact Finset.sum_biUnion h

theorem sector_exponential (R s : Occ k) (z : ℂ) :
    NormedSpace.exp ℂ (z • regionG J R) * sector J s =
    NormedSpace.exp ℂ (z • regionG J (R ∩ s)) * sector J s := by
  have e : travels (regionG J R) (regionG J (R ∩ s)) (sector J s) := by
    rw [travels,trim_left,(sector_block_commute s R).eq]
  have f : travels (regionG J (R ∩ s)) (regionG J (R ∩ s)) (sector J s) :=
    (sector_block_commute s _).symm.eq
  exact (show _ = _ from travels_exp e z).trans (Eq.symm (travels_exp f z))

theorem expand_components (A s : Occ k) (R : C → Occ k)
    {l : List C} (hl : l.Nodup)
    (hd : (l.toFinset : Set C).PairwiseDisjoint R)
    (hu : l.toFinset.biUnion R = A ∩ s) (z : ℂ) :
    NormedSpace.exp ℂ (z • regionG J A) * sector J s =
    ∑ t ∈ l.toFinset.powerset, chosenProduct (fun i => markedOp z (regionG J (R i))) t l *
      sector J s := by
  rw [← Finset.sum_mul,chosen_sum _ hl,region_product z R hl,← region_partition R _ hd,hu]
  exact sector_exponential _ _ _

end Monitoring
