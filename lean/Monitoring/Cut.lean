import Monitoring.Row
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Monitoring
open Finset

/-- A finite chain numbered from 0 to L - 1, with no boundary terms
    at its outer ends. -/
def cuts (L : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range (L - 1)).filter fun b => ¬ (b ∈ A ↔ b+1 ∈ A)

def depth (i b : ℕ) := if i ≤ b then b - i else i - (b+1)

/-- Each cut is charged on its A side only. -/
def toll (A : Finset ℕ) (z : ℝ) (i b : ℕ) : ℝ :=
  if i ≤ b ↔ b ∈ A then z ^ (depth i b + 1) else 0

def profile (L : ℕ) (A : Finset ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  ∑ b ∈ cuts L A, toll A z i b

variable {A : Finset ℕ} {L i b j : ℕ} {z : ℝ}

theorem toll_nonneg (h : 0 ≤ z) : 0 ≤ toll A z i b := by
  unfold toll
  split
  · exact pow_nonneg h _
  · exact le_rfl

theorem profile_nonneg (h : 0 ≤ z) : 0 ≤ profile L A z i :=
  sum_nonneg fun _ _ => toll_nonneg h

theorem crossing {P : ℕ → Prop} (hi : P i) (hj : ¬P j) (h : i ≤ j) :
    ∃ b, i ≤ b ∧ b < j ∧ P b ∧ ¬P (b+1) := by
  induction j, h using Nat.le_induction with
  | base => exact (hj hi).elim
  | succ j hij ih =>
    by_cases h' : P j
    · exact ⟨j, hij, Nat.lt_succ_self j, h', hj⟩
    obtain ⟨b, hb, hb', h₁, h₂⟩ := ih h'
    exact ⟨b, hb, Nat.lt_succ_of_lt hb', h₁, h₂⟩

theorem price_of_distance (h : 0 ≤ z) (h' : z ≤ 1)
    (hi : i ∈ A) (hi' : i < L) (hj : j ∉ A) (hj' : j < L) :
    z ^ Nat.dist i j ≤ profile L A z i := by
  rcases le_total i j with hij | hji
  · obtain ⟨b, ib, bj, left, right⟩ :=
      crossing (P := fun k => k ∈ A) hi hj hij
    have hb : b ∈ cuts L A :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), fun e => right (e.mp left)⟩
    apply le_trans _ (single_le_sum (f := toll A z i) (fun _ _ => toll_nonneg h) hb)
    rw [toll, if_pos (iff_of_true ib left), depth, if_pos ib, Nat.dist_eq_sub_of_le hij]
    exact pow_le_pow_of_le_one h h' (by omega)
  · obtain ⟨b, jb, bi, left, right⟩ :=
      crossing (P := fun k => k ∉ A) hj (not_not.mpr hi) hji
    have hb : b ∈ cuts L A :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), fun e => right (fun h => left (e.mpr h))⟩
    have ib : ¬ i ≤ b := by omega
    apply le_trans _ (single_le_sum (f := toll A z i) (fun _ _ => toll_nonneg h) hb)
    rw [toll, if_pos (iff_of_false ib left), depth, if_neg ib,
      Nat.dist_eq_sub_of_le_right hji]
    exact pow_le_pow_of_le_one h h' (by omega)

theorem geometric_cap (N : ℕ) (h : 0 ≤ z) (h' : z < 1) :
    (∑ n ∈ range N, z ^ (n+1)) ≤ z / (1-z) := by
  have e (k : ℕ) : (∑ n ∈ range k, z ^ (n+1)) * (1-z) = z - z ^ (k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ z (k+1)]
      ring
  rw [le_div_iff₀ (sub_pos.mpr h'), e]
  exact sub_le_self _ (pow_nonneg h _)

theorem sum_toll (cut : b ∈ cuts L A) (rangeA : ∀ i ∈ A, i < L)
    (h : 0 ≤ z) (h' : z < 1) : (∑ i ∈ A, toll A z i b) ≤ z / (1-z) := by
  let S := A.filter (fun i => i ≤ b ↔ b ∈ A)
  let d := fun i => depth i b
  have bSmall : b < L-1 := mem_range.mp (mem_filter.mp cut).1
  have inj : Set.InjOn d S := by
    intro i hi j hj he
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    change depth i b = depth j b at he
    by_cases hb : b ∈ A
    · rw [depth, if_pos (ei.mpr hb), depth, if_pos (ej.mpr hb)] at he
      have := ei.mpr hb
      have := ej.mpr hb
      omega
    · have ei' := mt ei.mp hb
      have ej' := mt ej.mp hb
      rw [depth, if_neg ei', depth, if_neg ej'] at he
      omega
  have subset : S.image d ⊆ range L := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hL := rangeA i (mem_filter.mp hi).1
    apply mem_range.mpr
    unfold d depth
    split <;> omega
  calc
    _ = ∑ n ∈ S.image d, z ^ (n+1) := by
      rw [sum_image inj]
      unfold S d
      rw [sum_filter]
      rfl
    _ ≤ ∑ n ∈ range L, z ^ (n+1) := sum_le_sum_of_subset_of_nonneg subset
      (fun _ _ _ => pow_nonneg h _)
    _ ≤ _ := geometric_cap L h h'

theorem sum_profile (rangeA : ∀ i ∈ A, i < L) (h : 0 ≤ z) (h' : z < 1) :
    (∑ i ∈ A, profile L A z i) ≤ (cuts L A).card * (z / (1-z)) := by
  unfold profile
  rw [sum_comm]
  exact (sum_le_sum (fun _ hb => sum_toll hb rangeA h h')).trans_eq (by simp)
end Monitoring
