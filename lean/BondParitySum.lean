import BondParityMixed
import BondMobius

/-! Both the measured operators and their budgets sum exactly back
to the respective unsplit quantities, before any absolute values on
the remaining component expansion. -/
noncomputable section
namespace Monitoring.Bond
open Finset
variable {D Ω I : Type*} [DecidableEq I] {i : I} {s t : Finset I} {R : ℝ}

theorem profile_insert (s : Finset I) (ht : i ∉ t) :
    profile (insert i s) t R = profile s t R := by
  unfold profile
  apply prod_congr rfl
  intro j hj
  have he : j ≠ i := fun h => ht (h ▸ hj)
  simp [he]

theorem profile_nonneg (s t : Finset I) (hr : 1 < R) : 0 ≤ profile s t R :=
  prod_nonneg fun _ _ => oddRate_nonneg hr _

theorem profile_total (t : Finset I) (hr : 1 < R) :
    ∑ s ∈ t.powerset, profile s t R = ((R-1)⁻¹)^t.card := by
  induction t using Finset.induction_on with
  | empty => simp [profile]
  | @insert i t ht ih =>
    rw [sum_powerset_insert ht,← sum_add_distrib,card_insert_of_not_mem ht,
      pow_succ',← ih,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hi := not_mem_mono (mem_powerset.mp hs) ht
    have he : ∀ a : Finset I, profile a (insert i t) R =
        oddRate (decide (i ∈ a)) R * profile a t R := by
      intro a
      rw [profile,profile,prod_insert ht]
    rw [he,he,profile_insert s ht,← add_mul]
    simpa only [hi,decide_false,mem_insert_self,decide_true] using
      congrArg (fun x => x * profile s t R) (oddRate_sum hr)

variable {l : List I}
    (F G : (I → ℂ) → Ω → Operator D)

theorem byParity_add (s : Finset I) (l : List I) :
    byParity s l (F+G) = byParity s l F + byParity s l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    rw [byParity,byParity,byParity,← ih]
    apply congrArg (byParity s l)
    ext x ω a b
    simp only [markedEdge,parityBond,Pi.add_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,smul_eq_mul]
    ring

theorem byParity_insert (s : Finset I) (hi : i ∉ l) :
    byParity (insert i s) l F = byParity s l F := by
  induction l generalizing F with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    simp only [byParity,mem_insert,Ne.symm hi.1,false_or]
    exact ih _ hi.2

theorem byParity_total (hl : l.Nodup) :
    ∑ s ∈ l.toFinset.powerset, byParity s l F = mixed l F := by
  induction l generalizing F with
  | nil => simp [byParity,mixed]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hn : i ∉ l.toFinset := by simpa using hl.1
    rw [List.toFinset_cons,sum_powerset_insert hn,← sum_add_distrib,mixed,← ih _ hl.2]
    refine sum_congr rfl fun s hs => ?_
    have hi := not_mem_mono (mem_powerset.mp hs) hn
    rw [byParity,byParity,byParity_insert _ s hl.1,← byParity_add]
    apply congrArg (byParity s l)
    funext x ω
    simp only [Pi.add_apply,markedEdge,hi,decide_false,mem_insert_self,decide_true]
    exact parityBond_sum (fun z => F (Function.update x i z) ω)

end Monitoring.Bond