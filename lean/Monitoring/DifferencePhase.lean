import Monitoring.Exchange
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Max
/-! The Jordan-Wigner parity signs on differing occupations. -/
noncomputable section
namespace Monitoring
open Finset Complex
open scoped symmDiff
variable {k : ℕ}

abbrev Occ (k : ℕ) := Finset (Fin k)

def labelParity (s : Occ k) : Bool := decide (s.card % 2 = 0)

def bitPhase (s : Occ k) (j : Fin k) : ℂ :=
  I * (-1)^((s.filter (fun i => i < j)).card)

def totalPhase (n : ℕ) : ℂ := if n % 2 = 0 then 1 else I

theorem phase_step (n : ℕ) : I * (-1)^n * totalPhase n = totalPhase (n+1) := by
  by_cases he : n % 2 = 0
  · have h1 : (n+1) % 2 ≠ 0 := by omega
    rw [totalPhase,totalPhase,if_pos he,if_neg h1, (Nat.even_iff.mpr he).neg_one_pow,
      mul_one,mul_one]
  · have h1 : (n+1) % 2 = 0 := by omega
    have h2 : Odd n := Nat.odd_iff.mpr (by omega)
    rw [totalPhase,totalPhase,if_neg he,if_pos h1,h2.neg_one_pow]
    simp

theorem phase_product (s : Occ k) : (∏ j ∈ s, bitPhase s j) = totalPhase s.card := by
  induction s using Finset.induction_on_max with
  | h0 => simp [totalPhase]
  | step a s h ih =>
    have hn : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have e : (insert a s).filter (fun i => i < a) = s := by
      rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem h]
    have g : (∏ j ∈ s, bitPhase (insert a s) j) = ∏ j ∈ s, bitPhase s j := by
      refine prod_congr rfl ?_
      intro j hj
      rw [bitPhase,filter_insert,if_neg (not_lt_of_ge (h j hj).le)]
      rfl
    rw [prod_insert hn,g,ih,bitPhase,e,card_insert_of_not_mem hn,phase_step]

theorem phase_parity (a c : Occ k) :
    totalPhase (a ∆ c).card = if labelParity a = labelParity c then 1 else I := by
  have h : Disjoint (a \ c) (c \ a) := by
    rw [Finset.disjoint_left]
    exact fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have e : (a ∆ c).card = (a \ c).card + (c \ a).card := card_union_of_disjoint h
  have h1 := card_sdiff_add_card_inter a c
  have h2 := card_sdiff_add_card_inter c a
  rw [inter_comm c a] at h2
  have hp : (a ∆ c).card % 2 = 0 ↔ labelParity a = labelParity c := by
    simp only [labelParity,decide_eq_decide]
    omega
  simp only [totalPhase,hp]

end Monitoring
