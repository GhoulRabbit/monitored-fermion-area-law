import SearchSlots
import SearchNumerics

/-! A complete rooted collection has k occupied slots among at most
(k+1)Δ queries. The unprocessed frontier and the remaining edge count
drop in total after each row. This proves the bound also for cycles. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {s : Finset V} {t u : Finset E} {Δ n : ℕ}

def encode (ends : E → Finset V) (Δ : ℕ) : ℕ → Finset V → Finset E → Finset ℕ
  | 0,_,_ => ∅
  | n+1,s,t =>
    if hn : s.Nonempty then
      let x := Classical.choose hn
      combine Δ (bits ends x t)
        (encode ends Δ n (after ends s x (batch ends x t)) (t \ batch ends x t))
    else ∅

theorem encode_valid (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hr : Reached ends s t) (hn : s.card + t.card ≤ n) :
    encode ends Δ n s t ⊆ range (n*Δ) ∧ (encode ends Δ n s t).card = t.card := by
  induction n generalizing s t with
  | zero =>
    have ht : t.card = 0 := by omega
    simp [encode,ht]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [encode,hr.no_start]
    let x := Classical.choose hs
    have hx : x ∈ s := Classical.choose_spec hs
    obtain ⟨hi,hc⟩ := ih (hr.rest x) (after_room h2 hx hn)
    rw [encode,dif_pos hs]
    refine ⟨combine_range (bits_range (hd x) _) hi,?_⟩
    rw [combine_card (bits_range (hd x) _),bits_card,hc,
      card_sdiff (batch_inc _ _ _)]
    exact Nat.add_sub_of_le (card_le_card (batch_inc _ _ _))

theorem encode_inj (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hr : Reached ends s t) (hs : Reached ends s u)
    (ht : s.card + t.card ≤ n) (hu : s.card + u.card ≤ n)
    (he : encode ends Δ n s t = encode ends Δ n s u) : t = u := by
  induction n generalizing s t u with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    rw [hr.no_start,hs.no_start]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · rw [hr.no_start,hs.no_start]
    let x := Classical.choose hn
    have hx : x ∈ s := Classical.choose_spec hn
    rw [encode,encode,dif_pos hn,dif_pos hn] at he
    obtain ⟨hb,hc⟩ := combine_inj (bits_range (hd x) t) (bits_range (hd x) u) he
    have hbu : batch ends x t = batch ends x u :=
      Subset.antisymm (bits_subset (t:=t) (u:=u) (le_of_eq hb)) (bits_subset (t:=u) (u:=t) (le_of_eq hb.symm))
    have ht' := hr.rest x
    have hn' := after_room h2 hx ht
    rw [hbu] at ht' hn' hc
    have hup := ih ht' (hs.rest x) hn' (after_room h2 hx hu) hc
    have h := batch_inc ends x t
    rw [hbu] at h
    rw [← union_sdiff_of_subset h, hup, union_sdiff_of_subset (batch_inc _ _ _)]

theorem rooted_card (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (S : Finset (Finset E)) (k : ℕ) (x : V)
    (hr : ∀ t ∈ S, Reached ends {x} t)
    (hc : ∀ t ∈ S, t.card = k) :
    S.card ≤ ((k+1)*Δ).choose k := by
  have room (t : Finset E) (ht : t ∈ S) : ({x} : Finset V).card + t.card ≤ k+1 := by
    rw [card_singleton,hc t ht,add_comm]
  rw [← card_range ((k+1)*Δ),← card_powersetCard]
  apply card_le_card_of_injOn (encode ends Δ (k+1) {x})
  · intro t ht
    obtain ⟨ha,hb⟩ := encode_valid h2 hd (hr t ht) (room t ht)
    exact mem_powersetCard.mpr ⟨ha,hb.trans (hc t ht)⟩
  exact fun t ht u hu he => encode_inj h2 hd (hr t ht) (hr u hu) (room t ht) (room u hu) he

theorem rooted_exp (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (S : Finset (Finset E)) (k : ℕ) (x : V)
    (hr : ∀ t ∈ S, Reached ends {x} t)
    (hc : ∀ t ∈ S, t.card = k) :
    (S.card:ℝ) ≤ (Real.exp 1 * Δ)^k :=
  (Nat.cast_le.mpr (rooted_card h2 hd S k x hr hc)).trans (choose_exp k Δ)

end Monitoring.Frontier