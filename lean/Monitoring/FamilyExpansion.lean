import Monitoring.ExpandMarks

/-! Grouping labelled histories by the components actually marked. -/
noncomputable section
namespace Monitoring
open Finset Matrix
variable {C H : Type*} [DecidableEq C]
  {D : Type*} [Fintype D] [DecidableEq D]

def activeList (l : List C) (p : Finset C) := l.filter (fun c => decide (c ∈ p))

theorem active_mem {l : List C} {p : Finset C} {c : C} :
    c ∈ (activeList l p).toFinset ↔ c ∈ l ∧ c ∈ p := by
  simp [activeList]

theorem chosen_restrict (T : C → Operator D) (l : List C) {s p : Finset C} (h : s ⊆ p) :
    chosenProduct T s (activeList l p) = chosenProduct T s l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases e : c ∈ p
    · have g : activeList (c :: l) p = c :: activeList l p := by simp [activeList,e]
      rw [g,chosenProduct,chosenProduct,ih]
    · have g : activeList (c :: l) p = activeList l p := by simp [activeList,e]
      rw [g,chosenProduct,if_neg (fun a => e (h a)),ih]

def supported (l : List C) (S : Finset H) (p : H → Finset C) :=
  S.biUnion (fun h => (activeList l (p h)).toFinset.powerset)

theorem supported_subset (l : List C) (S : Finset H) (p : H → Finset C) :
    supported l S p ⊆ l.toFinset.powerset := by
  intro t ht
  obtain ⟨_,_,hg⟩ := mem_biUnion.mp ht
  exact mem_powerset.mpr fun c hc => List.mem_toFinset.mpr
    (active_mem.mp (mem_powerset.mp hg hc)).1

theorem supported_sum (l : List C) (S : Finset H) (p : H → Finset C)
    (T : C → Operator D) (U : H → Operator D) :
    (∑ h ∈ S, ∑ t ∈ (activeList l (p h)).toFinset.powerset,
      chosenProduct T t (activeList l (p h)) * U h) =
      ∑ t ∈ supported l S p, chosenProduct T t l * ∑ h ∈ S with t ⊆ p h, U h := by
  have es (h : H) (hh : h ∈ S) :
      (supported l S p).filter (fun t => t ⊆ p h) = (activeList l (p h)).toFinset.powerset := by
    ext t
    constructor
    · intro ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      have hm' := mem_powerset.mp (supported_subset l S p hm)
      exact mem_powerset.mpr fun c hc => active_mem.mpr ⟨List.mem_toFinset.mp (hm' hc),hp hc⟩
    · intro ht
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨h,hh,ht⟩,fun c hc =>
        (active_mem.mp (mem_powerset.mp ht hc)).2⟩
  simp only [Finset.mul_sum,Finset.sum_filter,mul_ite_zero]
  rw [Finset.sum_comm (s:=supported l S p)]
  apply Finset.sum_congr rfl
  intro h hh
  rw [← Finset.sum_filter,es h hh]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [chosen_restrict T l (show t ⊆ p h from fun c hc =>
    (active_mem.mp (mem_powerset.mp ht hc)).2)]

variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem grouped_history (A : Occ k) (R : C → Occ k) (l : List C)
    (S : Finset H) (p : H → Finset C) (s : H → Occ k) (hl : l.Nodup)
    (hd : ∀ h ∈ S, ((activeList l (p h)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ h ∈ S, (activeList l (p h)).toFinset.biUnion R = A ∩ s h)
    (z : ℂ) (U : H → DoubleOp (Occ k × J)) :
    NormedSpace.exp ℂ (z • regionG J A) * (∑ h ∈ S, sector J (s h) * U h) =
      ∑ t ∈ supported l S p, chosenProduct (fun i => markedOp z (regionG J (R i))) t l *
        ∑ h ∈ S with t ⊆ p h, sector J (s h) * U h := by
  rw [Finset.mul_sum,← supported_sum l S p _ (fun h => sector J (s h) * U h)]
  apply Finset.sum_congr rfl
  intro h hh
  have h' : (activeList l (p h)).Nodup := hl.filter _
  rw [← Matrix.mul_assoc,expand_components A (s h) R h' (hd h hh) (hu h hh) z,Finset.sum_mul]
  simp only [Matrix.mul_assoc]

end Monitoring
