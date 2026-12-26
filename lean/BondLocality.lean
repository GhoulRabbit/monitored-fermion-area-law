import BondCells
import BondGridExterior

/-! Exact locality of a connected component. Agreement at each cell and
on every incident edge (including missing chords) fixes reachability
from its root. No condition away from the component is needed. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {k n : ℕ} {ends : I → Occ k}
    {S T : Finset (Cell n k)} {h g : Tape k I n}

def touched (ends : I → Occ k) (D : Occ k) : Finset I :=
  univ.filter fun i => ∃ x ∈ D, x ∈ ends i

omit [DecidableEq I] in
theorem mem_touched {D : Occ k} {i : I} :
    i ∈ touched ends D ↔ ∃ x ∈ D, x ∈ ends i := by
  simp [touched]

def sameOn (ends : I → Occ k) (S : Finset (Cell n k)) (h g : Tape k I n) :=
  matchesAt (fun j => touched ends (sites S j)) (sites S) h g

def cellEq (ends : I → Occ k) (h g : Tape k I n) (a : Cell n k) : Prop :=
  (∀ i, a.2 ∈ ends i →
     (i ∈ (read n g a.1.val).1.1 ↔ i ∈ (read n h a.1.val).1.1) ∧
     (i ∈ (read n g a.1.val).1.2 ↔ i ∈ (read n h a.1.val).1.2)) ∧
  (a.2 ∈ (read n g a.1.val).2.1 ↔ a.2 ∈ (read n h a.1.val).2.1) ∧
  (a.2 ∈ (read n g a.1.val).2.2 ↔ a.2 ∈ (read n h a.1.val).2.2)

theorem local_iff :
    sameOn ends S h g ↔ ∀ a ∈ S, cellEq ends h g a := by
  constructor
  · intro he a ha
    have e := he a.1.val (by omega)
    have hm := mem_sites.mpr ha
    refine ⟨fun i hi => ?_,e.2.1 _ hm,e.2.2 _ hm⟩
    have ht := mem_touched.mpr ⟨a.2,hm,hi⟩
    exact ⟨by simpa [ht] using Finset.ext_iff.mp e.1.1 i,
      by simpa [ht] using Finset.ext_iff.mp e.1.2 i⟩
  intro he j hj
  let a : Fin (n+1) := ⟨j,by omega⟩
  have hu (x : Fin k) (hx : x ∈ sites S j) := he (a,x) (mem_sites.mp hx)
  refine ⟨⟨?_,?_⟩,fun x hx => (hu x hx).2.1,fun x hx => (hu x hx).2.2⟩
  · ext i
    by_cases hi : i ∈ touched ends (sites S j)
    · obtain ⟨x,hx,he'⟩ := mem_touched.mp hi
      simpa only [mem_inter,hi,and_true] using ((hu x hx).1 i he').1
    simp [hi]
  ext i
  by_cases hi : i ∈ touched ends (sites S j)
  · obtain ⟨x,hx,he'⟩ := mem_touched.mp hi
    simpa only [mem_inter,hi,and_true] using ((hu x hx).1 i he').2
  simp [hi]

omit [Fintype I] [DecidableEq I] in
theorem cellEq.step {a b : Cell n k} (he : cellEq ends h g a) :
    Step ends h a b ↔ Step ends g a b := by
  constructor
  · rintro (⟨ht,i,hi,hx,hy⟩ | ⟨hx,ht,hi⟩ | ⟨hx,ht,hi⟩)
    · exact Or.inl ⟨ht,i,((he.1 i hx).1).mpr hi,hx,hy⟩
    · exact Or.inr (Or.inl ⟨hx,ht,he.2.1.mpr hi⟩)
    exact Or.inr (Or.inr ⟨hx,ht,he.2.2.mpr hi⟩)
  rintro (⟨ht,i,hi,hx,hy⟩ | ⟨hx,ht,hi⟩ | ⟨hx,ht,hi⟩)
  · exact Or.inl ⟨ht,i,((he.1 i hx).1).mp hi,hx,hy⟩
  · exact Or.inr (Or.inl ⟨hx,ht,he.2.1.mp hi⟩)
  exact Or.inr (Or.inr ⟨hx,ht,he.2.2.mp hi⟩)

theorem sameOn.fixed {a : Cell n k} (he : sameOn ends (cluster ends h a) h g) :
    cluster ends h a = cluster ends g a := by
  have hp {b c : Cell n k} (hb : ReflTransGen (Step ends h) a b) :
      Step ends h b c ↔ Step ends g b c :=
    (local_iff.mp he b (mem_cluster.mpr hb)).step
  ext x
  rw [mem_cluster,mem_cluster]
  constructor
  · intro hx
    induction hx with
    | refl => exact .refl
    | tail hb hi ih => exact ih.tail ((hp hb).mp hi)
  intro hx
  induction hx with
  | refl => exact .refl
  | tail _ hi ih => exact ih.tail ((hp ih).mpr hi)

end Monitoring.Bond
