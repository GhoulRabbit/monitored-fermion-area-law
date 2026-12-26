import SearchEntry

/-! A selection rule determines the second row of labels from the
first. One prescribed leg, on either face, therefore fixes one bit of
the first row once the edge set and the sign set are known. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {t s : Finset E}

structure Signed (ends : E → Finset V) (v : V) (T : Finset H)
    (edge sig : H → Finset E) (mask : H → Finset V) : Prop where
  reaches : ∀ i ∈ T, Reached ends {v} (edge i)
  inside : ∀ i ∈ T, mask i ⊆ {v} ∪ (edge i).biUnion ends
  support : ∀ i ∈ T, sig i ⊆ edge i
  unique : Set.InjOn (fun i => (edge i,sig i,mask i)) ↑T

def Fixed (v : V) (T : Finset H) (edge sig : H → Finset E) (mask : H → Finset V) :=
  ∀ i ∈ T, ∀ j ∈ T, edge i = edge j → sig i = sig j →
    (v ∈ mask i ↔ v ∈ mask j)

theorem Signed.restrict {U : Finset H}
    (h : Signed ends v T edge sig mask) (hu : U ⊆ T) : Signed ends v U edge sig mask :=
  ⟨fun i hi => h.reaches i (hu hi),fun i hi => h.inside i (hu hi),
    fun i hi => h.support i (hu hi),h.unique.mono hu⟩

omit [DecidableEq E] [DecidableEq V] in
theorem Fixed.restrict {U : Finset H}
    (h : Fixed v T edge sig mask) (hu : U ⊆ T) : Fixed v U edge sig mask :=
  fun i hi j hj => h i (hu hi) j (hu hj)

theorem Signed.count (h : Signed ends v T edge sig mask)
    (h2 : ∀ e, (ends e).card ≤ 2)
    (ht : ∀ i ∈ T, edge i = t) (hs : ∀ i ∈ T, sig i = s) :
    T.card ≤ 2*2^t.card ∧ (Fixed v T edge sig mask → T.card ≤ 2^t.card) := by
  rcases T.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨i,hi⟩ := hn
  have hr := (h.reaches i hi).size h2
  rw [ht i hi,card_singleton] at hr
  let S : Finset V := {v} ∪ t.biUnion ends
  have hv : v ∈ S := by simp [S]
  have hin : ∀ j ∈ T, mask j ⊆ S := by
    intro j hj
    unfold S
    rw [← ht j hj]
    exact h.inside j hj
  have inj : Set.InjOn mask ↑T := by
    intro j hj k hk he
    exact h.unique hj hk (Prod.ext ((ht j hj).trans (ht k hk).symm)
      (Prod.ext ((hs j hj).trans (hs k hk).symm) he))
  change S.card ≤ 1+t.card at hr
  constructor
  · have hc : T.card ≤ S.powerset.card :=
      card_le_card_of_injOn mask (fun j hj => mem_powerset.mpr (hin j hj)) inj
    rw [card_powerset] at hc
    exact (hc.trans (Nat.pow_le_pow_right (by norm_num) hr)).trans_eq
      (by rw [pow_add,pow_one])
  intro hf
  have hc : T.card ≤ (S.erase v).powerset.card := by
    refine card_le_card_of_injOn (fun j => (mask j).erase v)
      (fun j hj => mem_powerset.mpr (erase_subset_erase _ (hin j hj))) ?_
    intro j hj k hk he
    change (mask j).erase v = (mask k).erase v at he
    apply inj hj hk
    have heq := hf j hj k hk ((ht j hj).trans (ht k hk).symm)
      ((hs j hj).trans (hs k hk).symm)
    by_cases hj' : v ∈ mask j
    · rw [← insert_erase hj',he,insert_erase (heq.mp hj')]
    rw [erase_eq_of_not_mem hj',erase_eq_of_not_mem (mt heq.mpr hj')] at he
    exact he
  rw [card_powerset,card_erase_of_mem hv] at hc
  exact hc.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end Monitoring.Frontier