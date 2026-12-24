import Monitoring.SectorSign

/-! A unitary word for each subset of the modes. For the subsets of first
generators we also record its only possible nonzero vacancy entry. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame
open scoped symmDiff
variable {k : ℕ}

def signed (I : Index k) (W : Mat k) : Prop :=
  ∀ a, chainMajorana a * W = signature I a • (W * chainMajorana a)

def supports (I : Index k) (W : Mat k) : Prop :=
  (∀ a ∈ I, a.2 = false) → ∀ B, B ≠ I.image Prod.fst → W ∅ B = 0

theorem sign_insert {I : Index k} {u : Mode k} (hu : u ∉ I) (a : Mode k) :
    signature (insert u I) a = signature I a * (if u=a then 1 else -1) := by
  by_cases e : u = a
  · subst u
    simp [signature,card_insert_of_not_mem hu,hu,pow_succ]
  by_cases ha : a ∈ I <;> simp [signature,card_insert_of_not_mem hu,e,Ne.symm e,pow_succ,ha]

theorem signed_add {I : Index k} {u : Mode k} {W : Mat k} (hu : u ∉ I)
    (hw : signed I W) : signed (insert u I) (W * chainMajorana u) := by
  intro a
  rw [← Matrix.mul_assoc,hw,smul_mul_assoc,sign_insert hu]
  by_cases e : u = a
  · subst u
    simp [Matrix.mul_assoc]
  · rw [if_neg e,Matrix.mul_assoc,cliff_cross chain_relations e]
    simp [Matrix.mul_assoc]

theorem supports_add {I : Index k} {u : Mode k} {W : Mat k} (hu : u ∉ I)
    (hw : supports I W) : supports (insert u I) (W * chainMajorana u) := by
  intro h B hB
  have h0 : u.2 = false := h u (mem_insert_self _ _)
  have hI : ∀ i ∈ I, i.2 = false := fun i hi => h i (mem_insert_of_mem hi)
  have h1 : u.1 ∉ I.image Prod.fst := by
    intro e
    obtain ⟨i,hi,he⟩ := mem_image.mp e
    exact hu ((Prod.ext he ((hI i hi).trans h0.symm)) ▸ hi)
  have flip : I.image Prod.fst ∆ {u.1} = (insert u I).image Prod.fst := by
    ext i
    rw [image_insert]
    by_cases e : i = u.1 <;> simp [mem_symmDiff,e,h1]
  rw [Matrix.mul_apply]
  refine sum_eq_zero ?_
  intro J _
  by_cases e : J = I.image Prod.fst
  · subst J
    rw [majorana_entry,flip,if_neg hB,mul_zero]
  rw [hw hI J e,zero_mul]

theorem has_word (I : Index k) :
    ∃ W : Mat k, W * Wᴴ = 1 ∧ signed I W ∧ supports I W := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,by simp,?_,?_⟩
    · intro a
      simp [signature]
    · intro _ B h
      simp only [image_empty] at h
      exact one_apply_ne h.symm
  | @insert u I hu ih =>
    obtain ⟨W,hW,hs,hb⟩ := ih
    refine ⟨W * chainMajorana u,?_,signed_add hu hs,supports_add hu hb⟩
    rw [conjTranspose_mul,chain_star,Matrix.mul_assoc,← Matrix.mul_assoc (chainMajorana u),
      cliff_square chain_relations,Matrix.one_mul,hW]

def word (I : Index k) : Mat k := (has_word I).choose

theorem word_unit (I : Index k) : word I * (word I)ᴴ = 1 := (has_word I).choose_spec.1
theorem word_signed (I : Index k) : signed I (word I) := (has_word I).choose_spec.2.1
theorem word_supports (I : Index k) : supports I (word I) := (has_word I).choose_spec.2.2

end Monitoring.Sector
