import BondExpansion
import SearchFaces

/-! Recover the two-face labelling rule from a nonzero, actually
selected two-copy history. Both endpoints of every selected bond
are accounted for by their local incidence switches. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset Twist Frame Clip Sector Frontier
open scoped symmDiff Kronecker
variable {k : ℕ} {Ω J I : Type*} [DecidableEq J] [Fintype J] [DecidableEq I]

def atSite (j : Fin k) (s : Occ k) := decide (j ∈ s)

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem bit_xor (j : Fin k) (s t : Occ k) :
    Frontier.bit j (s ∆ t) =
      (if atSite j s then (1 : ℂ) else -1) * (if atSite j t then (1 : ℂ) else -1) := by
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;>
    simp [Frontier.bit,character,atSite,hs,ht,mem_symmDiff]

def characterMap (J : Type*) (j : Fin k) :
    DoubleOp (Occ k × J) →ₗ[ℂ] DoubleOp (Occ k × J) where
  toFun X := Matrix.of fun a b => Frontier.bit j (oddLabel a) * X a b * Frontier.bit j (oddLabel b)
  map_add' _ _ := by ext; simp [mul_add,add_mul]
  map_smul' _ _ := by ext; simp; ring

def both (J : Type*) [DecidableEq J] [Fintype J] (s t : Occ k) :
    DoubleOp (Occ k × J) →ₗ[ℂ] DoubleOp (Occ k × J) where
  toFun X := sector J s * X * sector J t
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

variable {j : Fin k} {v : I → Bool} {K : (I → ℂ) → Ω → Mat k}

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Flip.double (h : Flip (atSite j) v K) (J : Type*) [Fintype J] [DecidableEq J] :
    Covariant (characterMap J j) v (bondPair J K) 1 := by
  intro y ω
  rw [one_smul]
  ext a b
  simp only [characterMap,LinearMap.coe_mk,AddHom.coe_mk,of_apply,oddLabel,bit_xor,
    bondPair,pairOp,onFirst,kroneckerMap_apply,h y ω,grade_entries]
  ring

theorem both_character (j : Fin k) (s t : Occ k) (X : DoubleOp (Occ k × J)) :
    both J s t (characterMap J j X) =
      (Frontier.bit j s * Frontier.bit j t) • both J s t X := by
  ext a b
  simp only [both,characterMap,LinearMap.coe_mk,AddHom.coe_mk,of_apply,sector,
    diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : oddLabel a = s <;> by_cases g : oddLabel b = t <;> simp [h,g]
  ring

theorem double_selection (h : Flip (atSite j) v K)
    (s t : Occ k) (a : Finset I) {l : List I} (hl : l.Nodup) {ω : Ω}
    (hn : sector J s * byParity a l (bondPair J K) 0 ω * sector J t ≠ 0) :
    Frontier.bit j s = Frontier.bit j t * signOf v a l := by
  have he := (h.double J).selection a hl ω (both J s t) (both_character j s t) hn
  rw [one_mul] at he
  rw [← he,← mul_assoc,mul_comm (Frontier.bit j t) (Frontier.bit j s),mul_assoc]
  have hs : Frontier.bit j t * Frontier.bit j t = 1 := by
    by_cases ht : j ∈ t <;> simp [Frontier.bit,character,ht]
  rw [hs,mul_one]

theorem slab_sign {ends : I → Finset (Fin k)}
    (hf : ∀ j, Flip (atSite j) (fun e => decide (j ∈ ends e)) K) {u : Finset I}
    {i : (Finset I × Finset I) × Occ k × Occ k}
    (hi : i ∈ (Histories.slab J u K).live) (j : Fin k) :
    Frontier.bit j i.2.1 = Frontier.bit j i.2.2 * incidentSign ends j i.1.1 i.1.2 := by
  obtain ⟨_,ω,hw⟩ := (Histories.slab J u K).survive hi
  have he := double_selection (J:=J) (ω:=ω) (hf j) i.2.1 i.2.2 i.1.2
    (nodup_toList i.1.1) hw
  rw [signOf,toList_toFinset] at he
  exact he

end Monitoring.Bond