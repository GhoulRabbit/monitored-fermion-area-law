import BondSlabSign

/-! Actual finite keys of nonzero components. A connected support
does not remember a discovery site. For a singleton with an occupied leg
the site is recovered from its upper mask. The lower mask is forced. -/
noncomputable section
namespace Monitoring.Bond
open Finset Frontier Frame
open scoped Classical
variable {I : Type*} [DecidableEq I] {k N : ℕ}
    {ends : I → Finset (Fin k)} {x : Fin k} {e s : Finset I}
    {u d : Occ k}

abbrev Face (k : ℕ) (I : Type*) := (Finset I × Finset I) × Occ k × Occ k

theorem incident_nonzero (ends : I → Finset (Fin k)) (x : Fin k) (e s : Finset I) :
    incidentSign ends x e s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases h : decide (x ∈ ends i) <;> cases g : decide (i ∈ s) <;>
    simp only [edgeSign,h,g,character] <;> norm_num

theorem incident_outside (hx : x ∉ e.biUnion ends) (s : Finset I) :
    incidentSign ends x e s = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  have h : x ∉ ends i := fun he => hx (mem_biUnion.mpr ⟨i,hi,he⟩)
  simp [edgeSign,h]

def Law (ends : I → Finset (Fin k)) (i : Face k I) : Prop :=
  ∀ x, bit x i.2.1 = bit x i.2.2 * incidentSign ends x i.1.1 i.1.2

theorem Law.lower (h : Law ends ((e,s),u,d)) {v : Fin k}
    (hu : u ⊆ {v} ∪ e.biUnion ends) : d ⊆ {v} ∪ e.biUnion ends := by
  intro x hx
  by_contra he
  have ho : x ∉ e.biUnion ends := fun hh => he (mem_union_right _ hh)
  have hi : bit x u = bit x d * incidentSign ends x e s := h x
  rw [incident_outside ho,mul_one] at hi
  exact he (hu ((bit_equal hi).mpr hx))

theorem Law.unique {i j : Face k I} (hi : Law ends i) (hj : Law ends j)
    (he : i.1.1 = j.1.1) (hs : i.1.2 = j.1.2) (hu : i.2.1 = j.2.1) : i = j := by
  refine Prod.ext (Prod.ext he hs) (Prod.ext hu ?_)
  ext x
  apply bit_equal
  apply mul_right_cancel₀ (incident_nonzero ends x j.1.1 j.1.2)
  have hi' := hi x
  rw [he,hs,hu,hj x] at hi'
  exact hi'.symm

def LocalFace (ends : I → Finset (Fin k)) (i : Face k I) : Prop :=
  ∃ v, Reached ends {v} i.1.1 ∧ i.2.1 ⊆ {v} ∪ i.1.1.biUnion ends

variable {Ω J : Type*} [DecidableEq J] [Fintype J]
    {U : Fin N → (I → ℂ) → Ω → Mat k} {a : Fin N → Finset I}

def faces (J : Type*) [DecidableEq J] [Fintype J]
    (ends : I → Finset (Fin k)) (a : Fin N → Finset I)
    (U : Fin N → (I → ℂ) → Ω → Mat k) : Finset (Fin N × Face k I) :=
  univ.biUnion fun n =>
    (((Histories.slab J (a n) (U n)).live).filter (LocalFace ends)).image (Prod.mk n)

theorem mem_faces {i : Fin N × Face k I} :
    i ∈ faces J ends a U ↔
      i.2 ∈ (Histories.slab J (a i.1) (U i.1)).live ∧ LocalFace ends i.2 := by
  rcases i with ⟨n,i⟩
  simp [faces]

def blocks (J : Type*) [DecidableEq J] [Fintype J] (a : Fin N → Finset I)
    (hf : ∀ n j, Flip (atSite j) (fun e => decide (j ∈ ends e)) (U n)) :
    Blocks ends
      (fun i : ↥(faces J ends a U) => i.val.2.1.1)
      (fun i => i.val.2.1.2) (fun i => i.val.2.2.1) := by
  have hs (i : ↥(faces J ends a U)) : Law ends i.val.2 :=
    slab_sign (hf i.val.1) (mem_faces.mp i.property).1
  have hl (i : ↥(faces J ends a U)) := (mem_faces.mp i.property).2
  choose f ht hu using hl
  refine ⟨f,fun i => i.val.2.2.2,fun i => i.val.1.val,ht,hu,?_,?_,hs,?_⟩
  · intro i
    exact Law.lower (hs i) (hu i)
  · intro i
    have he := (Histories.slab J (a i.val.1) (U i.val.1)).survive (mem_faces.mp i.property).1
    exact (mem_choices.mp (mem_product.mp he.1).1).2
  intro i j hn he hsig hm _
  exact Subtype.ext (Prod.ext (Fin.ext hn) ((hs i).unique (hs j) he hsig hm))

end Monitoring.Bond