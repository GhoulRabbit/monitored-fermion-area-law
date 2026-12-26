import BondInject

/-! Decoding the finite block set from the generated catalogue.
The decoding uses a representative solely to enumerate its cells.
Injectivity follows from reconstruction of the two masks and both
bond sets at each cell. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation Frontier Search Search.Ports Frame
open scoped Classical
variable {I J Ω : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {c d : Key n k I} {p q : Finset (Tile ends n) × Fin k}

def Describes (ends : I → Occ k) (c : Key n k I) (p : Finset (Tile ends n) × Fin k) :=
  ∃ (h : Tape k I n) (hb : balanced ends h), joined h ∧ Symmetric (Step ends h) ∧
    p.2 ∈ (read n h n).2.1 ∧ c = item ends h p.2 ∧
    p.1 = pieces hb (cluster ends h (crown n p.2))

theorem Describes.complete (hp : Describes ends c p) : (ports ends n).Complete p.1 := by
  obtain ⟨_,hb,hj,hs,_,_,he⟩ := hp
  rw [he]
  exact pieces_complete hb hj hs _

theorem Describes.unique (hp : Describes ends c p) (hq : Describes ends d q)
    (he : p.1 = q.1) : c = d := by
  obtain ⟨_,_,_,_,_,rfl,ep⟩ := hp
  obtain ⟨_,_,_,_,_,rfl,eq⟩ := hq
  exact pieces_injective (ep.symm.trans (he.trans eq))

theorem Describes.hit (hp : Describes ends c p) :
    ∃ i ∈ p.1, (crown n p.2,true) ∈ (ports ends n).gives i := by
  obtain ⟨_,hb,_,_,hu,_,he⟩ := hp
  rw [he]
  exact marks_hit hb hu

variable [NeZero k]

def decode (ends : I → Occ k) (c : Key n k I) : Finset (Tile ends n) × Fin k :=
  if e : ∃ p, Describes ends c p then e.choose else (∅,0)

theorem decoded (h : ∃ p, Describes ends c p) : Describes ends c (decode ends c) := by
  rw [decode,dif_pos h]
  exact h.choose_spec

variable [Fintype J] [DecidableEq J] {A : ℕ → Finset I}
    {U : ℕ → (I → ℂ) → Ω → Mat k} {D : Occ k} {l : List (Fin k)}

theorem catalogue_describes (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j))
    (hc : c ∈ catalog J ends A U n D) : Describes ends c (decode ends c) := by
  obtain ⟨h,hh,hc⟩ := mem_biUnion.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have hm := ((tape J A U n).survive hh).1
  have hb := balanced_of_live hf hh
  exact decoded ⟨(pieces hb (cluster ends h (crown n x)),x),h,hb,tape_joined hm,
    symmetric_step ends hm,(mem_inter.mp hx).2,rfl,rfl⟩

theorem list_describes (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j))
    (hc : c ∈ (components J ends A U n l).L.toFinset) : Describes ends c (decode ends c) := by
  change c ∈ (catalog J ends A U n l.toFinset).toList.toFinset at hc
  rw [toList_toFinset] at hc
  exact catalogue_describes hf hc

def occupied (J : Type*) [Fintype J] [DecidableEq J] (A : ℕ → Finset I)
    (n : ℕ) (l : List (Fin k))
    (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j)) :
    Occupied (ports ends n) (components J ends A U n l).L.toFinset := by
  refine ⟨fun c => (decode ends c).1,fun _ hc => (list_describes hf hc).complete,?_⟩
  intro c hc d hd he
  exact (list_describes hf hc).unique (list_describes hf hd) he

end Monitoring.Bond
