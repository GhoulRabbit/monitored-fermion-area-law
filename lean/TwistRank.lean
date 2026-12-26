import TwistNorm

/-! On a product input the pairing counts marks in the first copy when the
second copy is vacant.  We keep the spectator indices throughout. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def vacant (q : Occ k) (V : Matrix (Occ k) J ℂ) : Prop :=
  ∀ b i, V b i ≠ 0 → Disjoint q b

def join (U V : Matrix (Occ k) J ℂ) : Twin k J :=
  Matrix.of fun a b => U a.1 a.2 * V b.1 b.2

theorem join_empty (U : Matrix (Occ k) J ℂ) {q : Occ k} {V : Matrix (Occ k) J ℂ}
    (hV : vacant q V) : empty q (join U V) := by
  intro a b h
  apply hV b.1 b.2
  intro e
  exact h (by simp [join,e])

theorem filter_mask {q b : Occ k} (hb : Disjoint q b) (a : Occ k) :
    wgt q a b = if q ⊆ a then 1 else 0 := by
  have he : q ⊆ a ∆ b ↔ q ⊆ a := by
    have aux (i : Fin k) (hi : i ∈ q) : i ∈ a ∆ b ↔ i ∈ a := by
      have hn := disjoint_left.mp hb hi
      simp [mem_symmDiff,hn]
    exact ⟨fun le i hi => (aux i hi).mp (le hi), fun le i hi => (aux i hi).mpr (le hi)⟩
  simp only [wgt,he,sign,disjoint_iff_inter_eq_empty.mp hb,card_empty,pow_zero]

theorem term_join (U : Matrix (Occ k) J ℂ) {q : Occ k} {V : Matrix (Occ k) J ℂ}
    (hV : vacant q V) (a b : Occ k × J) :
    term q (join U V) (join U V) a b =
      (if q ⊆ a.1 then ‖U a.1 a.2‖^2 else 0) * ‖V b.1 b.2‖^2 := by
  rw [term,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [join,of_apply,norm_mul,mul_pow]
  by_cases hb : V b.1 b.2 = 0
  · simp [hb]
  · rw [filter_mask (hV _ _ hb)]
    split <;> simp

variable [Fintype J]

def marked (q : Occ k) (U : Matrix (Occ k) J ℂ) : ℝ :=
  ∑ a : Occ k, if q ⊆ a then Clip.weight (fun j => U a j) else 0

theorem marked_nn (q : Occ k) (U : Matrix (Occ k) J ℂ) : 0 ≤ marked q U := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact Clip.weight_nn _
  · exact le_rfl

theorem pair_join (U : Matrix (Occ k) J ℂ) {q : Occ k} {V : Matrix (Occ k) J ℂ}
    (hV : vacant q V) :
    pair q (join U V) (join U V) = marked q U * probabilityWeight V := by
  simp only [pair,term_join U hV, ← mul_sum, ← sum_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Clip.weight_rows]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases hq : q ⊆ a <;> simp [hq,Clip.weight]

end Monitoring.Twist
