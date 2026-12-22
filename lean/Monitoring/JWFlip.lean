import Monitoring.SchmidtHom

/-! Local Jordan-Wigner flips act isometrically on the two-copy trace norm. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def jwSign (j : Fin k) (a : Occ k) : ℂ := (-1)^((a.filter (fun i => i < j)).card)

theorem jw_square (j : Fin k) (a : Occ k) : jwSign j a * jwSign j a = 1 := by
  rw [jwSign,← mul_pow]
  simp

theorem jw_star (j : Fin k) (a : Occ k) : star (jwSign j a) = jwSign j a := by
  simp [jwSign]

theorem sign_xor (a c : Occ k) : (-1:ℂ)^(a ∆ c).card = (-1:ℂ)^a.card * (-1:ℂ)^c.card := by
  have h : Disjoint (a \ c) (c \ a) := by
    rw [Finset.disjoint_left]
    exact fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have e : (a ∆ c).card = (a \ c).card + (c \ a).card := card_union_of_disjoint h
  have h1 := card_sdiff_add_card_inter a c
  have h2 := card_sdiff_add_card_inter c a
  rw [inter_comm c a] at h2
  have hd : a.card + c.card = (a ∆ c).card + 2*(a ∩ c).card := by omega
  rw [← pow_add,hd,pow_add,pow_mul]
  norm_num

theorem jw_xor (j : Fin k) (a c : Occ k) :
    jwSign j (a ∆ c) = jwSign j a * jwSign j c := by
  have h : (a ∆ c).filter (fun i => i < j) =
      a.filter (fun i => i < j) ∆ c.filter (fun i => i < j) := by
    ext i
    by_cases he : i < j <;> simp [mem_symmDiff,he]
  rw [jwSign,h,sign_xor]
  rfl

theorem jw_flip (j : Fin k) (a : Occ k) : jwSign j (a ∆ {j}) = jwSign j a := by
  have e : ({j} : Occ k).filter (fun i => i < j) = ∅ := by
    ext i
    by_cases h : i = j <;> simp [h]
  rw [jw_xor]
  simp [jwSign,e]

abbrev Twin (k : ℕ) (J : Type*) := Matrix (Occ k × J) (Occ k × J) ℂ

def pairFlip (j : Fin k) (X : Twin k J) : Twin k J :=
  Matrix.of fun a b => jwSign j (a.1 ∆ b.1) *
    X (flipCopy {j} a) (flipCopy {j} b)

theorem pairFlip_square (j : Fin k) (X : Twin k J) : pairFlip j (pairFlip j X) = X := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [pairFlip,of_apply,flipCopy,Equiv.coe_fn_mk,xor_both,xor_twice,
    ← mul_assoc,jw_square,one_mul]

def oddAt (j : Fin k) (X : Twin k J) : Prop := ∀ i l, X i l ≠ 0 → j ∈ i.1 ∆ l.1

def evenAt (j : Fin k) (X : Twin k J) : Prop := ∀ i l, X i l ≠ 0 → j ∉ i.1 ∆ l.1

theorem rotate_single (j : Fin k) (X : Twin k J) (a b : Occ k × J) :
    rotateSites {j} X a b = if j ∈ a.1 ∆ b.1 then Complex.I * pairFlip j X a b else X a b := by
  simp only [rotateSites,of_apply,prod_singleton,select_xor,symmDiff_comm b.1 a.1]
  split
  next h =>
    have he : ({j} : Occ k) ∩ (a.1 ∆ b.1) = {j} := by
      ext i
      by_cases g : i = j <;> simp [g,h]
    simp [he,legPhase,h,bitPhase,pairFlip,flipCopy,jwSign,mul_assoc]
  next h =>
    have he : ({j} : Occ k) ∩ (a.1 ∆ b.1) = ∅ := by
      ext i
      by_cases g : i = j <;> simp [g,h]
    have f (r : Occ k) : r ∆ ∅ = r := by ext; simp [mem_symmDiff]
    simp [he,legPhase,h,f]

theorem rotate_odd {j : Fin k} {X : Twin k J} (h : oddAt j X) :
    rotateSites {j} X = Complex.I • pairFlip j X := by
  ext a b
  rw [rotate_single,Matrix.smul_apply,smul_eq_mul]
  split
  · rfl
  next hn =>
    have h₁ := not_not.mp (mt (h a b) hn)
    have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hn))
    simp [pairFlip,h₁,h₂]

theorem rotate_even {j : Fin k} {X : Twin k J} (h : evenAt j X) :
    rotateSites {j} X = X := by
  ext a b
  rw [rotate_single]
  split
  next hp =>
    have h₁ := not_not.mp (mt (h a b) (not_not.mpr hp))
    have h₂ := not_not.mp (mt (h (flipCopy {j} a) (flipCopy {j} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using not_not.mpr hp))
    simp [pairFlip,h₁,h₂]
  · rfl

variable [DecidableEq J] [Fintype J]

theorem pairFlip_iso (j : Fin k) (X : Twin k J) :
    schmidtSum (pairFlip j X) = schmidtSum X := by
  let e : (Occ k × J) ≃ (Occ k × J) := flipCopy {j}
  let D := diagonal (fun a : Occ k × J => jwSign j a.1)
  have hu : Dᴴ * D = 1 := by
    unfold D
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    funext i
    simp only [Pi.star_apply,jw_star,jw_square]
  have he : pairFlip j X = D * ((D * (X.submatrix e e)ᵀ)ᵀ) := by
    ext a b
    simp only [D,e,diagonal_mul,transpose_apply,submatrix_apply,pairFlip,of_apply,jw_xor,mul_assoc]
  rw [he,schmidt_left_iso _ _ hu,schmidt_transpose,schmidt_left_iso _ _ hu,
    schmidt_transpose,schmidt_permutation]

end Monitoring
