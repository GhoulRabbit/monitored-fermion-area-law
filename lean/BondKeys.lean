import BondLocality

/-! A component is keyed by its spacetime support and the restrictions
of the two face masks and the two bond sets at every layer. Quotienting
by the choice of the first final site is automatic. -/
noncomputable section
namespace Monitoring.Bond
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {k n : ℕ} {ends : I → Occ k}
    {S T : Finset (Cell n k)} {h g : Tape k I n}

abbrev Key (n k : ℕ) (I : Type*) := Finset (Cell n k) × (Fin (n+1) → Face k I)

def trim (E : Finset I) (D : Occ k) (i : Face k I) : Face k I :=
  ((i.1.1 ∩ E, i.1.2 ∩ E), i.2.1 ∩ D, i.2.2 ∩ D)

omit [Fintype I] in
theorem trim_iff {E : Finset I} {D : Occ k} {i j : Face k I} :
    trim E D i = trim E D j ↔ reserved E D i j := by
  have eq (a b : Occ k) : a ∩ D = b ∩ D ↔ Twist.agrees D a b := by
    constructor
    · intro he x hx
      simpa [hx] using Finset.ext_iff.mp he.symm x
    intro he
    ext x
    by_cases hx : x ∈ D
    · simpa [hx] using (he x hx).symm
    simp [hx]
  simp only [trim,Prod.mk.injEq,eq,reserved]
  tauto

def key (ends : I → Occ k) (h : Tape k I n) (S : Finset (Cell n k)) : Key n k I :=
  (S,fun j => trim (touched ends (sites S j.val)) (sites S j.val) (read n h j.val))

theorem key_iff :
    key ends h S = key ends g S ↔ sameOn ends S h g := by
  constructor
  · intro he j hj
    exact trim_iff.mp (congrFun (congrArg Prod.snd he) ⟨j,by omega⟩)
  intro he
  refine Prod.ext rfl ?_
  funext j
  exact trim_iff.mpr (he j.val (by omega))

def crown (n : ℕ) (x : Fin k) : Cell n k := (Fin.last n,x)

def item (ends : I → Occ k) (h : Tape k I n) (x : Fin k) :=
  key ends h (cluster ends h (crown n x))

def marks (ends : I → Occ k) (D : Occ k) (h : Tape k I n) : Finset (Key n k I) :=
  (D ∩ (read n h n).2.1).image (item ends h)

def finalSites (D : Occ k) (c : Key n k I) : Occ k := D ∩ (c.2 (Fin.last n)).2.1

omit [Fintype I] [DecidableEq I] in
theorem mem_finalSites {D : Occ k} {c : Key n k I} {x : Fin k} :
    x ∈ finalSites D c ↔ x ∈ D ∧ x ∈ (c.2 (Fin.last n)).2.1 := mem_inter

theorem final_key {D : Occ k} {x : Fin k} :
    x ∈ finalSites D (key ends h S) ↔ x ∈ D ∧ x ∈ (read n h n).2.1 ∧ crown n x ∈ S := by
  rw [mem_finalSites]
  change (_ ∧ x ∈ (read n h n).2.1 ∩ sites S (Fin.last n).val) ↔ _
  rw [mem_inter,mem_sites]
  rfl

theorem keep_key {D : Occ k} {c : Key n k I} (hc : c ∈ marks ends D h) :
    c = key ends h c.1 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  rfl

theorem marked_iff {D : Occ k} {c : Key n k I} (hc : c ∈ marks ends D h) :
    c ∈ marks ends D g ↔ sameOn ends c.1 h g := by
  constructor
  · intro hg
    exact key_iff.mp ((keep_key hc).symm.trans (keep_key hg))
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  intro he
  have hx' : x ∈ D ∩ (read n g n).2.1 := by
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
      (local_iff.mp he (crown n x) (root_mem _ _ _)).2.1.mpr (mem_inter.mp hx).2⟩
  refine mem_image.mpr ⟨x,hx',?_⟩
  unfold item
  rw [← sameOn.fixed he]
  exact (key_iff.mpr he).symm

end Monitoring.Bond
