import BondExterior

/-! Free bond choices over a fixed local pattern. Both the support
and the odd powers are restricted to the touched edges. -/
noncomputable section
namespace Monitoring.Bond
open Finset
variable {I D Ω : Type*} [DecidableEq I] {e s A : Finset I}

theorem fixed_union {t : Finset I} (E : Finset I) (h : t ⊆ A \ E) :
    ((e ∩ E ∪ t) ∩ E = e ∩ E) ∧ ((e ∩ E ∪ t) \ E = t) := by
  constructor <;> ext i
  · by_cases hi : i ∈ E
    · have hn : i ∉ t := fun ht => (mem_sdiff.mp (h ht)).2 hi
      simp [hi,hn]
    simp [hi]
  by_cases hi : i ∈ E
  · have hn : i ∉ t := fun ht => (mem_sdiff.mp (h ht)).2 hi
    simp [hi,hn]
  simp [hi]

theorem fixed_complete {t : Finset I} (E : Finset I) (h : t ∩ E = e ∩ E) :
    e ∩ E ∪ t \ E = t := by
  rw [← h]
  ext i
  by_cases hi : i ∈ E <;> simp [hi]

theorem fixed_edges (E : Finset I) (he : e ⊆ A) (hs : s ⊆ e)
    (F : (I → ℂ) → Ω → Operator D) (ω : Ω) :
    (∑ i ∈ choices A with i.1 ∩ E = e ∩ E ∧ i.2 ∩ E = s ∩ E,
       byParity i.2 i.1.toList F 0 ω) =
      byParity (s ∩ E) (e ∩ E).toList (fun x => F (exterior (A \ E) x)) 0 ω := by
  have hd : Disjoint (e ∩ E) (A \ E) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  rw [← exterior_sum F hd (inter_subset_inter hs (Subset.refl E))]
  symm
  refine sum_bij' (fun i _ => (e ∩ E ∪ i.1, s ∩ E ∪ i.2))
    (fun i _ => (i.1 \ E, i.2 \ E)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨ht,hu⟩ := mem_choices.mp hi
    refine mem_filter.mpr ⟨mem_choices.mpr ⟨?_,?_⟩,
      (fixed_union (e:=e) E ht).1,(fixed_union (e:=s) E (hu.trans ht)).1⟩
    · exact union_subset ((inter_subset_left.trans he)) (ht.trans sdiff_subset)
    exact union_subset_union (inter_subset_inter hs (Subset.refl _)) hu
  · intro i hi
    obtain ⟨ht,hu⟩ := mem_choices.mp (mem_filter.mp hi).1
    exact mem_choices.mpr ⟨sdiff_subset_sdiff ht (Subset.refl _),
      sdiff_subset_sdiff hu (Subset.refl _)⟩
  · intro i hi
    obtain ⟨ht,hu⟩ := mem_choices.mp hi
    exact Prod.ext (fixed_union (e:=e) E ht).2 (fixed_union (e:=s) E (hu.trans ht)).2
  intro i hi
  exact Prod.ext (fixed_complete E (mem_filter.mp hi).2.1) (fixed_complete E (mem_filter.mp hi).2.2)

end Monitoring.Bond
