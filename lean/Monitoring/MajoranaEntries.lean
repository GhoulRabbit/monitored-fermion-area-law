import Monitoring.JWFlip
import Monitoring.MajoranaConservation

/-! Jordan-Wigner matrices with a spectator, in occupation coordinates. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff Kronecker
variable {k : ℕ} {J : Type*}

abbrev Mode (k : ℕ) := Fin k × Bool

def siteSign (i : Fin k) (a : Occ k) : ℂ := if i ∈ a then -1 else 1

def amplitude (u : Mode k) (a : Occ k) : ℂ :=
  jwSign u.1 a * (if u.2 then -Complex.I * siteSign u.1 a else 1)

theorem sign_toggle_self (i : Fin k) (a : Occ k) :
    siteSign i (a ∆ {i}) = -siteSign i a := by
  by_cases h : i ∈ a <;> simp [siteSign,mem_symmDiff,h]

theorem amplitude_other (i j : Fin k) (h : i ≠ j) (b : Bool) (a : Occ k) :
    amplitude (j,b) (a ∆ {i}) = amplitude (j,b) a * (if i < j then -1 else 1) := by
  have es : siteSign j (a ∆ {i}) = siteSign j a := by
    simp [siteSign,mem_symmDiff,h.symm]
  have eg : jwSign j {i} = if i < j then -1 else 1 := by
    unfold jwSign
    rw [show ({i} : Occ k) = insert i ∅ from rfl,filter_insert,filter_empty]
    split <;> simp
  simp only [amplitude,jw_xor,es,eg]
  ring

theorem amplitude_self (i : Fin k) (b : Bool) (a : Occ k) :
    amplitude (i,b) (a ∆ {i}) = star (amplitude (i,b) a) := by
  have g : star (siteSign i a) = siteSign i a := by unfold siteSign; split <;> simp
  cases b <;> simp only [amplitude,jw_flip,sign_toggle_self,Bool.false_eq_true,if_true,
    if_false,mul_one,StarMul.star_mul,jw_star,g,star_neg]
  simp [Complex.star_def]
  ring

theorem amplitude_product (i : Fin k) (b c : Bool) (a : Occ k) :
    amplitude (i,b) a * amplitude (i,c) (a ∆ {i}) +
      amplitude (i,c) a * amplitude (i,b) (a ∆ {i}) = if c = b then 1+1 else 0 := by
  have h : jwSign i a ^ 2 = 1 := by rw [pow_two,jw_square]
  have g : siteSign i a ^ 2 = 1 := by unfold siteSign; split <;> norm_num
  cases b <;> cases c <;> simp only [amplitude,jw_flip,sign_toggle_self,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_one] <;>
    ring_nf <;> simp [h,g,Complex.I_sq]

theorem amplitude_anti {i j : Fin k} (h : i ≠ j) (b c : Bool) (a : Occ k) :
    amplitude (i,b) a * amplitude (j,c) (a ∆ {i}) +
      amplitude (j,c) a * amplitude (i,b) (a ∆ {j}) = 0 := by
  rw [amplitude_other i j h,amplitude_other j i h.symm]
  rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1,not_lt_of_ge h1.le] <;> ring

theorem flipCopy_invol (i : Fin k) (a b : Occ k × J) :
    b = flipCopy {i} a ↔ a = flipCopy {i} b := by
  constructor
  · rintro rfl
    simp [flipCopy,xor_twice]
  · rintro rfl
    simp [flipCopy,xor_twice]

theorem flipCopy_comm (i j : Fin k) (a : Occ k × J) :
    flipCopy {i} (flipCopy {j} a) = flipCopy {j} (flipCopy {i} a) := by
  apply Prod.ext
  · change (a.1 ∆ {j}) ∆ {i} = (a.1 ∆ {i}) ∆ {j}
    rw [symmDiff_assoc,symmDiff_comm ({j} : Occ k),← symmDiff_assoc]
  · rfl

variable [DecidableEq J]

def majorana (J : Type*) [DecidableEq J] (u : Mode k) : Twin k J :=
  Matrix.of fun a b => if b = flipCopy {u.1} a then amplitude u a.1 else 0

theorem majorana_hermitian (u : Mode k) : (majorana J u)ᴴ = majorana J u := by
  obtain ⟨i,c⟩ := u
  ext a b
  simp only [conjTranspose_apply,majorana,of_apply]
  simp only [flipCopy_invol i b a]
  split
  next h =>
    subst b
    change star (amplitude (i,c) (a.1 ∆ {i})) = _
    rw [amplitude_self,star_star]
  · simp

variable [Fintype J]

theorem majorana_mul (u : Mode k) (X : Twin k J) (a b : Occ k × J) :
    (majorana J u * X) a b = amplitude u a.1 * X (flipCopy {u.1} a) b := by
  simp [Matrix.mul_apply,majorana,ite_mul]

theorem concrete_relations : majoranaRelations (majorana (k:=k) J) := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  ext a l
  rw [Matrix.add_apply,majorana_mul,majorana_mul]
  by_cases h : i = j
  · subst j
    have hf : flipCopy {i} (flipCopy {i} a) = a := by simp [flipCopy,xor_twice]
    simp only [majorana,of_apply,hf,Prod.mk.injEq,true_and]
    have e : ((if c = b then (1: Twin k J) + 1 else 0) a l) =
        (if c = b then (1: Twin k J) a l + (1: Twin k J) a l else 0) := by split <;> rfl
    rw [e]
    by_cases ha : l = a
    · subst l
      simpa using amplitude_product i b c a.1
    · simp [ha,Ne.symm ha]
  · simp only [majorana,of_apply,Prod.mk.injEq,Ne.symm h,false_and,if_false,
      Matrix.zero_apply,flipCopy_comm j i a]
    split
    · exact amplitude_anti h b c a.1
    · simp

end Monitoring
