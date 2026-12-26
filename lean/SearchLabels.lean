import SearchLedger
import Mathlib.Data.Finset.Powerset

/-! An even subset of vertical ports is determined by all but one
label. If one port is prescribed odd, a second label may be omitted
as well. The count allows all configurations with the required parity,
including zero-amplitude configurations. -/
noncomputable section
namespace Monitoring.Search
open Finset
variable {P H : Type*} [DecidableEq P] {s t r : Finset P} {a b : P}

theorem parity_erase (hs : Even s.card) (ht : Even t.card)
    (he : s.erase a = t.erase a) : s = t := by
  have hc := congrArg Finset.card he
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  by_cases ha : a ∈ s <;> by_cases hb : a ∈ t
  · rw [← insert_erase ha,he,insert_erase hb]
  · have := card_pos.mpr ⟨a,ha⟩
    rw [card_erase_of_mem ha,erase_eq_of_not_mem hb] at hc
    omega
  · have := card_pos.mpr ⟨a,hb⟩
    rw [card_erase_of_mem hb,erase_eq_of_not_mem ha] at hc
    omega
  rwa [erase_eq_of_not_mem ha,erase_eq_of_not_mem hb] at he

theorem omit_two (hs : Even s.card) (ht : Even t.card)
    (has : a ∈ s) (hat : a ∈ t) (hne : a ≠ b)
    (he : (s.erase b).erase a = (t.erase b).erase a) : s = t := by
  have h1 : a ∈ s.erase b := mem_erase.mpr ⟨hne,has⟩
  have h2 : a ∈ t.erase b := mem_erase.mpr ⟨hne,hat⟩
  apply parity_erase (a:=b) hs ht
  rw [← insert_erase h1,he,insert_erase h2]

variable {T : Finset H} {labels : H → Finset P} {k : ℕ}

theorem crossing_labels (hL : ∀ i ∈ T, labels i ⊆ r) (hi : Set.InjOn labels ↑T)
    (hp : ∀ i ∈ T, Even (labels i).card) (hsize : r.card ≤ 2*(k+1)) :
    T.card ≤ 2*4^k := by
  rcases r.eq_empty_or_nonempty with hr|hr
  · have h : T.card ≤ r.powerset.card :=
      card_le_card_of_injOn labels (fun i h => mem_powerset.mpr (hL i h)) hi
    rw [card_powerset,hr,card_empty,pow_zero] at h
    exact h.trans (show 0 < (2 : ℕ)*4^k by positivity)
  obtain ⟨a,ha⟩ := hr
  have h : T.card ≤ (r.erase a).powerset.card := by
    refine card_le_card_of_injOn (fun i => (labels i).erase a)
      (fun i h => mem_powerset.mpr (erase_subset_erase _ (hL i h))) ?_
    exact fun i h j g e => hi h g (parity_erase (hp i h) (hp j g) e)
  rw [card_powerset,card_erase_of_mem ha] at h
  have e : 2*4^k = 2^(1+2*k) := by rw [pow_add,pow_one,pow_mul]; norm_num
  rw [e]
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem entry_labels (hL : ∀ i ∈ T, labels i ⊆ r) (hi : Set.InjOn labels ↑T)
    (hp : ∀ i ∈ T, Even (labels i).card) (hsize : r.card ≤ 2*(k+1))
    (ha : ∀ i ∈ T, a ∈ labels i) :
    T.card ≤ 4^k := by
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨i,hm⟩ := hne
  have har := hL i hm (ha i hm)
  have hr : 2 ≤ r.card := by
    have h := card_le_card (hL i hm)
    have := card_pos.mpr ⟨a,ha i hm⟩
    obtain ⟨j,hj⟩ := hp i hm
    omega
  have hne' : (r.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem har]
    omega
  obtain ⟨b,hb⟩ := hne'
  obtain ⟨hba,hbr⟩ := mem_erase.mp hb
  have hab : a ∈ r.erase b := mem_erase.mpr ⟨Ne.symm hba,har⟩
  have h : T.card ≤ ((r.erase b).erase a).powerset.card := by
    refine card_le_card_of_injOn (fun j => ((labels j).erase b).erase a)
      (fun j h => mem_powerset.mpr (erase_subset_erase _ (erase_subset_erase _ (hL j h)))) ?_
    exact fun j h l g e =>
      hi h g (omit_two (hp j h) (hp l g) (ha j h) (ha l g) (Ne.symm hba) e)
  rw [card_powerset,card_erase_of_mem hab,card_erase_of_mem hbr] at h
  have e : 4^k = 2^(2*k) := by rw [pow_mul]; norm_num
  rw [e]
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end Monitoring.Search