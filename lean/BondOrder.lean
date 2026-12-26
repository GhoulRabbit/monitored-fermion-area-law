import BondChoices

/-! Signed finite differences in disjoint directions commute.
This identifies the signed term formed from two disjoint edge
sets with the nested two-step operator in either order. -/
noncomputable section
namespace Monitoring.Bond
open Finset Function
variable {D Ω I : Type*} [DecidableEq I]
    (F : (I → ℂ) → Ω → Operator D)
    {i j : I} {e s t u : Finset I} {l m : List I}

theorem marked_commute (hne : i ≠ j) (b c : Bool) :
    markedEdge i b (markedEdge j c F) = markedEdge j c (markedEdge i b F) := by
  ext x ω a d
  have he (z w : ℂ) : update (update x i z) j w = update (update x j w) i z := by
    funext p
    by_cases hp : p = i
    · subst p
      simp [update_of_ne hne]
    by_cases hq : p = j
    · subst p
      simp [update_of_ne hne.symm]
    simp [update_of_ne hp,update_of_ne hq]
  simp only [markedEdge,parityBond,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    smul_eq_mul,he]
  ring

theorem parity_perm (s : Finset I) (hp : l.Perm m) :
    byParity s l F = byParity s m F := by
  induction hp generalizing F with
  | nil => rfl
  | cons i h ih => exact ih _
  | swap i j l =>
    by_cases h : i = j
    · rw [h]
    simp only [byParity,marked_commute _ h]
  | trans _ _ ih ig => exact (ih F).trans (ig F)

theorem parity_restrict (h : ∀ i ∈ l, i ∈ s ↔ i ∈ t) :
    byParity s l F = byParity t l F := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [byParity,byParity]
    have he := h i (List.mem_cons_self ..)
    simp only [he]
    exact ih _ fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem parity_append (s : Finset I) (l m : List I) :
    byParity s (l ++ m) F = byParity s m (byParity s l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => exact ih _

theorem parity_union (het : Disjoint e t) (hs : s ⊆ e) (hu : u ⊆ t) :
    byParity (s ∪ u) (e ∪ t).toList F =
      byParity u t.toList (byParity s e.toList F) := by
  have hn : (e.toList ++ t.toList).Nodup :=
    List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,by
      intro i hi hj
      exact disjoint_left.mp het (mem_toList.mp hi) (mem_toList.mp hj)⟩
  have hp : (e ∪ t).toList.Perm (e.toList ++ t.toList) :=
    List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) hn (by simp)
  rw [parity_perm F _ hp,parity_append]
  have h₁ : ∀ i ∈ e.toList, i ∈ s ∪ u ↔ i ∈ s := by
    intro i hi
    have hx : i ∉ u := fun h => disjoint_left.mp het (mem_toList.mp hi) (hu h)
    simp [hx]
  have h₂ : ∀ i ∈ t.toList, i ∈ s ∪ u ↔ i ∈ u := by
    intro i hi
    have hx : i ∉ s := fun h => disjoint_left.mp het (hs h) (mem_toList.mp hi)
    simp [hx]
  rw [parity_restrict F h₁,parity_restrict _ h₂]

end Monitoring.Bond