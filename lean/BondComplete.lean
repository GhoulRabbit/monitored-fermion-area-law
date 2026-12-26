import BondPorts

/-! The actual visited blocks have exactly the closed, nonduplicated
ports and connectivity required by the counting lemma. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation Frontier Search
open scoped Classical
variable {I : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {h : Tape k I n} {a b c : Cell n k} {j : Port n k}

def pieces (hb : balanced ends h) (S : Finset (Cell n k)) :=
  S.image (tileAt hb)

theorem opposite_tile (hb : balanced ends h) (hj : joined h)
    (ha : a ∈ cluster ends h c) (he : j ∈ (ports ends n).asks (tileAt hb a)) :
    j.1 ∈ cluster ends h c ∧ j ∈ (ports ends n).gives (tileAt hb j.1) := by
  let b : Cell n k := (a.1,j.1.2)
  have at_b (h0 : j.1.2 ∈ (tileAt hb a).zone) :
      b ∈ cluster ends h c ∧ tileAt hb a = tileAt hb b :=
    ⟨tile_in hb ha rfl h0,tile_eq hb rfl h0⟩
  rw [asks_iff,tile_time] at he
  by_cases ht : j.2 = true
  · rw [if_pos ht] at he
    obtain ⟨h₁,h₂⟩ := at_b ((tileAt hb a).below he.2)
    have hd : b.2 ∈ (read n h b.1.val).2.2 := (tile_down hb b).mp (h₂ ▸ he.2)
    have hs : Step ends h b j.1 := Or.inr (Or.inr ⟨rfl,he.1,hd⟩)
    exact ⟨mem_cluster.mpr ((mem_cluster.mp h₁).tail hs),by
      rw [show j = (j.1,true) from Prod.ext rfl ht]
      exact (vertical_backward (a:=b) (b:=j.1) hb hj he.1 rfl hd).2⟩
  rw [if_neg ht] at he
  obtain ⟨h₁,h₂⟩ := at_b ((tileAt hb a).above he.2)
  have hu : b.2 ∈ (read n h b.1.val).2.1 := (tile_up hb b).mp (h₂ ▸ he.2)
  have hs : Step ends h b j.1 := Or.inr (Or.inl ⟨rfl,he.1,hu⟩)
  exact ⟨mem_cluster.mpr ((mem_cluster.mp h₁).tail hs),by
    rw [show j = (j.1,false) from Prod.ext rfl (Bool.eq_false_iff.mpr ht)]
    exact (vertical_forward (a:=b) (b:=j.1) hb hj he.1 rfl hu).2⟩

theorem pieces_complete (hb : balanced ends h) (hj : joined h) (hs : Symmetric (Step ends h))
    (c : Cell n k) : (ports ends n).Complete (pieces hb (cluster ends h c)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj'
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hj'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,hg⟩ := opposite_tile hb hj ha he
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (tileAt hb) hc,hg⟩
  · intro i hi j hj' hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj'
    exact disjoint_left.mpr fun _ ha hb' => hn ((gives_tile hb ha).trans (gives_tile hb hb').symm)
  intro u hu hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu.1 hi)
  by_contra no
  apply hu.2
  intro v hv
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hv
  have path := (ReflTransGen.symmetric hs (mem_cluster.mp ha)).trans (mem_cluster.mp hb')
  clear hb' hv
  induction path with
  | refl => exact hi
  | @tail b d hg he ih =>
    rcases tile_step hb hj he with eq | ⟨j,h1,h2⟩
    · exact eq ▸ ih
    by_contra hno
    have hd : d ∈ cluster ends h c := mem_cluster.mpr (((mem_cluster.mp ha).trans hg).tail he)
    exact no ⟨_,ih,_,mem_sdiff.mpr ⟨mem_image_of_mem (tileAt hb) hd,hno⟩,j,h1,h2⟩

end Monitoring.Bond
