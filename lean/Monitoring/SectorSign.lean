import Monitoring.ClipColumns

/-! The sum of conjugations by all 2k generators has a different
eigenvalue on each degree. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame
variable {k : ℕ}

abbrev Index (k : ℕ) := Finset (Mode k)

def signature (I : Index k) (a : Mode k) : ℂ :=
  (-1 : ℂ)^I.card * (if a ∈ I then -1 else 1)

def eigen (k j : ℕ) : ℂ := (-1:ℂ)^j * (2*k - 2*j)

theorem mode_card (k : ℕ) : Fintype.card (Mode k) = 2*k := by
  simp [Mode,Nat.mul_comm]

theorem signature_sum (I : Index k) :
    ∑ a, signature I a = eigen k I.card := by
  have h (a : Mode k) :
      (if a ∈ I then (-1:ℂ) else 1) = 1 - (if a ∈ I then (2:ℂ) else 0) := by
    split <;> norm_num
  unfold signature
  simp_rw [h]
  rw [← mul_sum,sum_sub_distrib,← sum_filter,show (univ.filter (· ∈ I)) = I by ext; simp,
    sum_const,sum_const,card_univ,mode_card,eigen]
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem phase_sum {j l k : ℕ} (h : j + l = 2*k) :
    (-1:ℂ)^j = (-1:ℂ)^l := by
  apply mul_right_cancel₀ (pow_ne_zero l (by norm_num : (-1:ℂ) ≠ 0))
  rw [← pow_add,← pow_add,h,← two_mul l,pow_mul (-1:ℂ) 2 k,pow_mul (-1:ℂ) 2 l]
  norm_num

theorem phase_cases (j : ℕ) : (-1:ℂ)^j = 1 ∨ (-1:ℂ)^j = -1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

theorem eigen_injective (k : ℕ) : Function.Injective (eigen k) := by
  intro i j h
  unfold eigen at h
  have phase : (-1:ℂ)^i = (-1:ℂ)^j ∨ (-1:ℂ)^i = -(-1:ℂ)^j := by
    rcases phase_cases i with a|a <;> rcases phase_cases j with c|c <;> simp [a,c]
  have same : (-1:ℂ)^i = (-1:ℂ)^j := by
    rcases phase with e|e
    · exact e
    rw [e,neg_mul,← mul_neg] at h
    have u := mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1:ℂ) ≠ 0)) h
    have z : (i:ℂ) + j = 2*k := by linear_combination u / 2
    exact phase_sum (by exact_mod_cast z : i+j=2*k)
  rw [same] at h
  have u := mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1:ℂ) ≠ 0)) h
  have z : (i:ℂ) = (j:ℂ) := by linear_combination -u / 2
  exact_mod_cast z

theorem signature_injective (k : ℕ) : Function.Injective (signature (k := k)) := by
  intro I J h
  have c : I.card = J.card := by
    apply eigen_injective k
    rw [← signature_sum,← signature_sum,h]
  ext a
  have e := congrFun h a
  rw [signature,signature,c] at e
  have hh := mul_left_cancel₀ (pow_ne_zero J.card (by norm_num : (-1:ℂ) ≠ 0)) e
  by_cases hi : a ∈ I <;> by_cases hj : a ∈ J <;> norm_num [hi,hj] at hh ⊢

end Monitoring.Sector
