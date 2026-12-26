import BondMixed
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! On Boolean bond configurations, iterated analytic differences give
the signed coefficients in the record-wise inclusion-exclusion formula. -/
noncomputable section
namespace Monitoring.Bond
open Finset Function
variable {I D Ω : Type*} [DecidableEq I]

def activate (s : Finset I) (i : I) : ℂ := if i ∈ s then 1 else 0

theorem activate_insert (i : I) (s : Finset I) :
    update (activate s) i 1 = activate (insert i s) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [activate]
  · simp [update_of_ne h, activate, h]

theorem activate_absent {i : I} {s : Finset I} (hi : i ∉ s) :
    update (activate s) i 0 = activate s := by
  have he : activate s i = 0 := if_neg hi
  rw [← he, update_eq_self]

def coefficient (F : (I → ℂ) → Ω → Operator D) (s : Finset I) (ω : Ω) :=
  ∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) • F (activate t) ω

theorem coefficient_insert (F : (I → ℂ) → Ω → Operator D) {i : I} {s : Finset I}
    (hi : i ∉ s) (ω : Ω) :
    coefficient F (insert i s) ω = coefficient (edge i F) s ω := by
  rw [coefficient, sum_powerset_insert hi, ← sum_add_distrib, coefficient]
  refine sum_congr rfl fun t ht => ?_
  have hn := not_mem_mono (mem_powerset.mp ht) hi
  have hc := card_le_card (mem_powerset.mp ht)
  rw [card_insert_of_not_mem hi, card_insert_of_not_mem hn,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_smul, edge, activate_insert,
    activate_absent hn, smul_sub, sub_eq_add_neg, add_comm]

theorem mixed_zero {l : List I} (hl : l.Nodup)
    (F : (I → ℂ) → Ω → Operator D) (ω : Ω) :
    mixed l F 0 ω = coefficient F l.toFinset ω := by
  induction l generalizing F with
  | nil =>
    have he : activate (∅ : Finset I) = 0 := by funext i; simp [activate]
    simp [mixed, coefficient, he]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [mixed, ih hl.2, List.toFinset_cons, coefficient_insert _ (by simpa using hl.1)]

theorem coefficient_sum (F : (I → ℂ) → Ω → Operator D) (s : Finset I) (ω : Ω) :
    (∑ t ∈ s.powerset, coefficient F t ω) = F (activate s) ω := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [coefficient]
  | @insert i s hi ih =>
    have step : (∑ t ∈ s.powerset, coefficient F (insert i t) ω) =
        ∑ t ∈ s.powerset, coefficient (edge i F) t ω := by
      exact sum_congr rfl fun t ht =>
        coefficient_insert F (not_mem_mono (mem_powerset.mp ht) hi) ω
    rw [sum_powerset_insert hi, step, ih, ih, edge, activate_insert, activate_absent hi]
    abel

theorem recover (F : (I → ℂ) → Ω → Operator D) (s : Finset I) (ω : Ω) :
    (∑ t ∈ s.powerset, mixed t.toList F 0 ω) = F (activate s) ω := by
  rw [← coefficient_sum F s ω]
  refine sum_congr rfl fun t _ => ?_
  rw [mixed_zero (Finset.nodup_toList _), Finset.toList_toFinset]

end Monitoring.Bond
