import SearchFrontier

/-! The code uses one row of Δ binary slots per visited vertex.
Only unrecorded edges are charged. Seeing a vertex for a second time
does not discard a chord. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {t u : Finset E} {Δ : ℕ}

def incident (ends : E → Finset V) (v : V) := univ.filter (fun e => v ∈ ends e)

open scoped Classical in
def label (ends : E → Finset V) (v : V) (e : E) : ℕ :=
  if h : e ∈ incident ends v then
    (Fintype.equivFin (↥(incident ends v)) ⟨e,h⟩).val else 0

theorem label_inj (ends : E → Finset V) (v : V) :
    Set.InjOn (label ends v) ↑(incident ends v) := by
  intro e he f hf h
  have he' : e ∈ incident ends v := he
  have hf' : f ∈ incident ends v := hf
  rw [label,dif_pos he',label,dif_pos hf'] at h
  exact congrArg Subtype.val ((Fintype.equivFin (↥(incident ends v))).injective (Fin.ext h))

theorem batch_inside (ends : E → Finset V) (v : V) (t : Finset E) :
    batch ends v t ⊆ incident ends v :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩

def bits (ends : E → Finset V) (v : V) (t : Finset E) :=
  (batch ends v t).image (label ends v)

theorem bits_range (hd : (incident ends v).card ≤ Δ) (t : Finset E) :
    bits ends v t ⊆ range Δ := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  have he' := batch_inside _ _ _ he
  rw [mem_range,label,dif_pos he']
  apply lt_of_lt_of_le (Fin.isLt _)
  simpa using hd

theorem bits_card (ends : E → Finset V) (v : V) (t : Finset E) :
    (bits ends v t).card = (batch ends v t).card := by
  exact card_image_of_injOn ((label_inj ends v).mono (batch_inside ends v t))

theorem bits_subset (he : bits ends v t ⊆ bits ends v u) :
    batch ends v t ⊆ batch ends v u := by
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_image.mp (he (mem_image_of_mem _ ha))
  have e : b = a := label_inj ends v (batch_inside _ _ _ hb) (batch_inside _ _ _ ha) h
  exact e ▸ hb

def combine (Δ : ℕ) (x y : Finset ℕ) := x ∪ y.image (fun i => i+Δ)

theorem combine_card {x y : Finset ℕ} (hx : x ⊆ range Δ) :
    (combine Δ x y).card = x.card + y.card := by
  have hd : Disjoint x (y.image (fun i => i+Δ)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    have := mem_range.mp (hx hi)
    omega
  rw [combine,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h =>
    Nat.add_right_cancel h)]

theorem combine_range {x y : Finset ℕ} {n : ℕ} (hx : x ⊆ range Δ)
    (hy : y ⊆ range (n*Δ)) : combine Δ x y ⊆ range ((n+1)*Δ) := by
  intro i hi
  rw [mem_range,Nat.succ_mul]
  rcases mem_union.mp hi with h|h
  · have := mem_range.mp (hx h)
    omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact Nat.add_lt_add_right (mem_range.mp (hy hj)) _

theorem combine_subset {x y z w : Finset ℕ} (hx : x ⊆ range Δ) (hz : z ⊆ range Δ)
    (he : combine Δ x y ⊆ combine Δ z w) : x ⊆ z ∧ y ⊆ w := by
  constructor
  · intro i hi
    rcases mem_union.mp (he (mem_union_left _ hi)) with h|h
    · exact h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have := mem_range.mp (hx hi)
    omega
  intro i hi
  have hi' : i+Δ ∈ combine Δ x y := mem_union_right _ (mem_image_of_mem _ hi)
  rcases mem_union.mp (he hi') with h|h
  · have := mem_range.mp (hz h)
    omega
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  have hji : j = i := Nat.add_right_cancel e
  exact hji ▸ hj

theorem combine_inj {x y z w : Finset ℕ} (hx : x ⊆ range Δ) (hz : z ⊆ range Δ)
    (he : combine Δ x y = combine Δ z w) : x = z ∧ y = w := by
  obtain ⟨h1,h2⟩ := combine_subset (y:=y) (w:=w) hx hz (le_of_eq he)
  obtain ⟨h3,h4⟩ := combine_subset (y:=w) (w:=y) hz hx (le_of_eq he.symm)
  exact ⟨Subset.antisymm h1 h3,Subset.antisymm h2 h4⟩

end Monitoring.Frontier