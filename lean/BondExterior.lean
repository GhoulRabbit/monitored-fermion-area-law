import BondOrder

/-! Exterior summation for signed differences. The exterior edges
are set to one. All omitted chords stay zero. There is no estimate
or tensor-factor hypothesis in this recordwise identity. -/
noncomputable section
namespace Monitoring.Bond
open Finset Function
variable {I D Ω : Type*} [DecidableEq I] {e s t : Finset I}
    (F : (I → ℂ) → Ω → Operator D)

def exterior (t : Finset I) (x : I → ℂ) (i : I) := if i ∈ t then 1 else x i

theorem exterior_update {i : I} (hi : i ∉ t) (x : I → ℂ) (z : ℂ) :
    exterior t (update x i z) = update (exterior t x) i z := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [exterior,hi]
  simp [exterior,update_of_ne hj]

theorem exterior_parity (s : Finset I) {l : List I} (ht : ∀ i ∈ l, i ∉ t) :
    byParity s l (fun x => F (exterior t x)) = fun x => byParity s l F (exterior t x) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    have hi := ht i (List.mem_cons_self ..)
    have he (b : Bool) :
        markedEdge i b (fun x => F (exterior t x)) = fun x => markedEdge i b F (exterior t x) := by
      funext x ω
      simp only [markedEdge,exterior_update hi]
    rw [byParity,byParity,he,ih _ (fun j hj => ht j (List.mem_cons_of_mem _ hj))]

theorem exterior_sum (het : Disjoint e t) (hs : s ⊆ e) (ω : Ω) :
    (∑ i ∈ choices t, byParity (s ∪ i.2) (e ∪ i.1).toList F 0 ω) =
       byParity s e.toList (fun x => F (exterior t x)) 0 ω := by
  rw [exterior_parity F s (fun _ hi => disjoint_left.mp het (mem_toList.mp hi))]
  have he : exterior t 0 = activate t := by funext i; rfl
  dsimp only
  rw [he,← sum_choices t (byParity s e.toList F) ω]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ht,hu⟩ := mem_choices.mp hi
  rw [parity_union F (het.mono_right ht) hs hu]

end Monitoring.Bond