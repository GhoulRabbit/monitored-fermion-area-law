import BondMultiGate
import BondMixedGate

/-! The operator cap and self-adjointness are imposed on the
physical bond alone. The other sign is a local parity conjugate,
even if the diagonal term is present. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}
variable [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}
    {d₁ d₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ}

variable {e : I} {D A : Mat k} {b : ℝ}

omit [DecidableEq I] in
theorem supportedPair.signed (h : supportedPair ends e D A) :
    D - A = D + A ∨ ∃ x : Fin k, D - A = grade (atSite x) (D + A) := by
  obtain ⟨n,z,i,j,hg,he⟩ := h
  have h1 := he 1
  have hm := he (-1)
  simp only [one_smul] at h1
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at hm
  rcases (ends e).eq_empty_or_nonempty with h0|⟨x,hx⟩
  · left
    rw [h1,hm]
    refine sum_congr rfl fun t _ => ?_
    have ht : (i t).1 = (j t).1 := by
      by_contra hn
      have hi : (i t).1 ∈ ends e := by simp [hg t hn]
      rw [h0] at hi
      simp at hi
    rw [if_pos ht,if_pos ht]
  right
  refine ⟨x,?_⟩
  rw [h1,hm,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul,grade_mul,single_grade,single_grade,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul]
  by_cases ht : (i t).1 = (j t).1
  · by_cases h' : x = (j t).1 <;> simp [ht,h',character]
  have hx' := hx
  rw [hg t ht,mem_insert,mem_singleton] at hx'
  rcases hx' with hx'|hx'
  · simp [hx',ht,character]
  simp [hx',ht,Ne.symm ht,character]

omit [DecidableEq I] in
theorem supportedPair.unpack (h : supportedPair ends e D A) (hd : (D+A)ᴴ = D+A)
    (hp : normCap (D+A) b) : Dᴴ = D ∧ Aᴴ = A ∧ normCap (D-A) b := by
  have hm : (D-A)ᴴ = D-A ∧ normCap (D-A) b := by
    rcases h.signed with he|⟨x,he⟩
    · rw [he]
      exact ⟨hd,hp⟩
    rw [he]
    refine ⟨?_,hp.grade_bound _⟩
    let P := parityUnit (atSite x)
    change (P * (D+A) * P)ᴴ = P * (D+A) * P
    rw [conjTranspose_mul,conjTranspose_mul,hd,show Pᴴ = P from selfParity _,Matrix.mul_assoc]
  have h1 := hm.1
  rw [conjTranspose_add] at hd
  rw [conjTranspose_sub] at h1
  refine ⟨?_,?_,hm.2⟩
  · ext i j
    have u := congrArg (fun B : Mat k => B i j) hd
    have v := congrArg (fun B : Mat k => B i j) h1
    simp only [Matrix.add_apply,Matrix.sub_apply] at u v
    linear_combination u / 2 + v / 2
  ext i j
  have u := congrArg (fun B : Mat k => B i j) hd
  have v := congrArg (fun B : Mat k => B i j) h1
  simp only [Matrix.add_apply,Matrix.sub_apply] at u v
  linear_combination u / 2 - v / 2

end Monitoring.Bond