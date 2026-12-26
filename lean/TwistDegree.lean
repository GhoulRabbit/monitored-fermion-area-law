import TwistPhysical
import SectorMix

/-! A unitary signed word has coefficients of modulus at most one after
rotation, and no other degrees occur. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame Clip Sector
variable {k : ℕ}

theorem signed_twirl {W : Mat k} {B : Index k} (h : signed B W) :
    twirl W = eigen k B.card • W := by
  have ht (i : Mode k) : turn i W = signature B i • W := by
    rw [turn, h, smul_mul_assoc, Matrix.mul_assoc, cliff_square chain_relations, Matrix.mul_one]
  simp only [twirl, ht, ← Finset.sum_smul, signature_sum]

theorem signed_degree {W : Mat k} {B : Index k} (h : signed B W) (P : Oriented k)
    (I : Index k) (hne : B.card ≠ I.card) : coeff (rotate P W) I = 0 := by
  have ht := twirl_balanced (rotate P W) (word I)
  have e : rotate P (eigen k B.card • W) = eigen k B.card • rotate P W := by
    rw [rotate, rotate, Matrix.mul_smul, Matrix.smul_mul]
  have hs : star (eigen k I.card) = eigen k I.card := by simp [eigen]
  rw [twirl_rotate, signed_twirl h, e, twirl_word, pair_left, pair_right, hs] at ht
  by_contra hh
  exact hne (eigen_injective k (mul_right_cancel₀ hh ht))

theorem unit_coeff {W : Mat k} (h : W * Wᴴ = 1) (P : Oriented k) (I : Index k) :
    ‖coeff (rotate P W) I‖ ≤ 1 := by
  have eq := parseval (rotate P W) (rotate P W)
  rw [rotate_pair, Sector.pair, h, Matrix.trace_one, div_self (by exact_mod_cast Fintype.card_ne_zero)] at eq
  have sum : ∑ b, ‖coeff (rotate P W) b‖ ^ 2 = 1 := by
    have e := congrArg Complex.re eq
    simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at e
    exact e
  have hh : ‖coeff (rotate P W) I‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun b => ‖coeff (rotate P W) b‖ ^ 2)
      (fun b _ => sq_nonneg _) (mem_univ I)).trans_eq sum
  nlinarith

def fixedDegree (n : ℕ) (P : Oriented k) (W : Mat k) : Prop :=
  ∀ I, ‖coeff (rotate P W) I‖ ≤ 1 ∧ (n ≠ I.card → coeff (rotate P W) I = 0)

theorem fixed_mid {n : ℕ} {P : Oriented k} {A B C : Mat k} (ha : fixedDegree n P A)
    (hb : fixedDegree n P B) (he : (2 : ℂ) • C = A + Complex.I • B) :
    fixedDegree n P C := by
  intro I
  have hs : (2 : ℂ) * coeff (rotate P C) I =
      coeff (rotate P A) I + Complex.I * coeff (rotate P B) I := by
    unfold coeff
    rw [← pair_left, ← pair_left]
    have e : (2:ℂ) • rotate P C = rotate P A + Complex.I • rotate P B := by
      unfold rotate
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, he, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    simp only [Sector.pair, Matrix.add_mul, Matrix.trace_add, add_div]
  constructor
  · have hle := (congrArg norm hs).le.trans (norm_add_le _ _)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at hle
    norm_num at hle
    linarith [(ha I).1, (hb I).1]
  · intro hn
    rw [(ha I).2 hn, (hb I).2 hn, mul_zero, add_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by norm_num)

end Monitoring.Twist
