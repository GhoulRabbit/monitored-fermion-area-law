import BondKeys

/-! The marked components selected by the actual final odd sites
have disjoint supports. A union of them is prescribed by local
constraints on the union of the supports. -/
noncomputable section
namespace Monitoring.Bond
open Finset
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] {k n : ℕ} {ends : I → Occ k}
    {h g : Tape k I n} {D : Occ k} {t : Finset (Key n k I)}

def footprint (t : Finset (Key n k I)) := t.biUnion Prod.fst

theorem same_family (ht : t ⊆ marks ends D h) :
    t ⊆ marks ends D g ↔ sameOn ends (footprint t) h g := by
  rw [local_iff]
  constructor
  · intro hg a ha
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp ha
    exact local_iff.mp ((marked_iff (ht hc)).mp (hg hc)) a he
  intro he c hc
  exact (marked_iff (ht hc)).mpr (local_iff.mpr fun a ha =>
    he a (mem_biUnion.mpr ⟨c,hc,ha⟩))

theorem union_marks (ends : I → Occ k) (D : Occ k) (h : Tape k I n) :
    (marks ends D h).biUnion (finalSites D) = D ∩ (read n h n).2.1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hc
    obtain ⟨hD,ho,_⟩ := final_key.mp hx
    exact mem_inter.mpr ⟨hD,ho⟩
  intro hx
  exact mem_biUnion.mpr ⟨item ends h x,mem_image_of_mem _ hx,final_key.mpr
    ⟨(mem_inter.mp hx).1,(mem_inter.mp hx).2,root_mem _ _ _⟩⟩

theorem final_sub {c : Key n k I} (hc : c ∈ marks ends D h) {x : Fin k}
    (hx : x ∈ finalSites D c) : crown n x ∈ c.1 := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  exact (final_key.mp hx).2.2

variable [DecidableEq J] [Fintype J] {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Frame.Mat k}

theorem support_disjoint (ends : I → Occ k) (D : Occ k) (hh : h ∈ (tape J A U n).S) :
    (marks ends D h : Set (Key n k I)).PairwiseDisjoint Prod.fst := by
  intro c hc d hd hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  obtain ⟨y,_,rfl⟩ := mem_image.mp hd
  exact hne (congrArg (key ends h) (cluster_eq hh ha hb))

theorem marks_disjoint (ends : I → Occ k) (D : Occ k) (hh : h ∈ (tape J A U n).S) :
    (marks ends D h : Set (Key n k I)).PairwiseDisjoint (finalSites D) := by
  intro c hc d hd hne
  exact disjoint_left.mpr fun _ h₁ h₂ =>
    disjoint_left.mp (support_disjoint ends D hh hc hd hne) (final_sub hc h₁) (final_sub hd h₂)

end Monitoring.Bond
