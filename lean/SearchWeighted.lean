import SearchSlots
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A weighted bound for all edge counts at once. The demand from
the remaining frontier is charged in the same step as the decision
to keep an edge. No expansion in powers of a geometric majorant is
needed. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {s : Finset V} {v : V} {t b : Finset E}
    {T : Finset (Finset E)} {n Δ : ℕ} {y A : ℝ}

omit [DecidableEq V] [Fintype E] in
theorem erase_edges (hb : ∀ t ∈ T, b ⊆ t) (y : ℝ) :
    ∑ t ∈ T, y^t.card =
      y^b.card * ∑ r ∈ T.image (fun t => t \ b), y^r.card := by
  have hin : Set.InjOn (fun t => t \ b) ↑T := by
    intro a ha c hc he
    have h : a \ b = c \ b := he
    rw [← union_sdiff_of_subset (hb a ha),h,union_sdiff_of_subset (hb c hc)]
  rw [sum_image hin,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [← pow_add,add_comm,card_sdiff_add_card_eq_card (hb t ht)]

omit [Fintype E] in
theorem selected (h2 : ∀ e, (ends e).card ≤ 2) (hy : 0 ≤ y) (ha : 1 ≤ A)
    (hv : v ∈ s) (hc : ∀ t ∈ T, Reached ends s t)
    (hr : ∀ t ∈ T, s.card+t.card ≤ n+1)
    (hb : ∀ t ∈ T, batch ends v t = b)
    (ih : ∀ (s' : Finset V) (S : Finset (Finset E)),
      (∀ t ∈ S, Reached ends s' t) → (∀ t ∈ S, s'.card + t.card ≤ n) →
      ∑ t ∈ S, y^t.card ≤ A^s'.card) :
    ∑ t ∈ T, y^t.card ≤ A^(s.card-1) * (y*A)^b.card := by
  have ha0 : 0 ≤ A := le_trans zero_le_one ha
  rcases T.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]; positivity
  obtain ⟨t,ht⟩ := hne
  have hs := after_card (t:=t) h2 hv
  rw [hb t ht] at hs
  have hle : (after ends s v b).card ≤ s.card-1 + b.card := by omega
  have ha' : ∑ r ∈ T.image (fun t => t \ b), y ^ r.card ≤
      A ^ (after ends s v b).card := by
    apply ih
    · intro r hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
      rw [← hb u hu]
      exact (hc u hu).rest v
    intro r hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    rw [← hb u hu]
    exact after_room h2 hv (hr u hu)
  rw [erase_edges (b:=b) (fun u hu => by rw [← hb u hu]; exact batch_inc _ _ _)]
  refine (mul_le_mul_of_nonneg_left (ha'.trans (pow_le_pow_right₀ ha hle))
    (pow_nonneg hy _)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

omit [Fintype E] in
theorem no_start_bound (hc : ∀ t ∈ T, Reached ends ∅ t) (hy : 0 ≤ y) :
    ∑ t ∈ T, y^t.card ≤ 1 := by
  have h : T ⊆ {∅} := fun t ht => mem_singleton.mpr (hc t ht).no_start
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => pow_nonneg hy _)).trans_eq
  simp

theorem weighted (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hy : 0 ≤ y) (ha : 1 ≤ A) (hl : (1+y*A)^Δ ≤ A)
    (hc : ∀ t ∈ T, Reached ends s t) :
    ∑ t ∈ T, y^t.card ≤ A^s.card := by
  have ha0 : 0 ≤ A := le_trans zero_le_one ha
  suffices ∀ (n : ℕ) (u : Finset V) (U : Finset (Finset E)),
      (∀ t ∈ U, Reached ends u t) → (∀ t ∈ U, u.card + t.card ≤ n) →
      ∑ t ∈ U, y^t.card ≤ A^u.card by
    exact this (s.card+Fintype.card E) s T hc
      (fun t _ => Nat.add_le_add_left (card_le_univ _) _)
  intro n
  induction n with
  | zero =>
    intro u U hu hn
    rcases U.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty]; positivity
    obtain ⟨t,ht⟩ := ne
    have := hn t ht
    have he : u = ∅ := card_eq_zero.mp (by omega)
    subst u
    simpa only [card_empty,pow_zero] using no_start_bound hu hy
  | succ n ih =>
    intro u U hu hn
    rcases u.eq_empty_or_nonempty with rfl|ne
    · simpa only [card_empty,pow_zero] using no_start_bound hu hy
    obtain ⟨x,hx⟩ := ne
    have hm : ∀ t ∈ U, batch ends x t ∈ (incident ends x).powerset :=
      fun _ _ => mem_powerset.mpr (batch_inside _ _ _)
    rw [← sum_fiberwise_of_maps_to hm (fun t => y^t.card)]
    calc
      _ ≤ ∑ b ∈ (incident ends x).powerset, A^(u.card-1) * (y*A)^b.card := by
        refine sum_le_sum fun b _ => selected h2 hy ha hx
          (fun t h => hu t (mem_filter.mp h).1) (fun t h => hn t (mem_filter.mp h).1)
          (fun _ h => (mem_filter.mp h).2) ih
      _ = A^(u.card-1) * (1+y*A)^(incident ends x).card := by
        rw [← mul_sum]
        congr 1
        symm
        simpa only [prod_const] using prod_one_add (f:=fun _ => y*A) (incident ends x)
      _ ≤ A^(u.card-1) * A := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀
          (show 1 ≤ 1+y*A by linarith [mul_nonneg hy ha0]) (hd x)).trans hl)
          (pow_nonneg ha0 _)
      _ = A^u.card := by
        rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]

theorem weighted_nonempty (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hy : 0 ≤ y) (ha : 1 ≤ A) (hl : (1+y*A)^Δ ≤ A)
    (hc : ∀ t ∈ T, Reached ends {v} t) (hne : ∅ ∉ T) :
    ∑ t ∈ T, y^t.card ≤ A-1 := by
  have h : ∀ t ∈ insert ∅ T, Reached ends {v} t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact fun u hu => False.elim (hu.2 (empty_subset u))
    exact hc _ ht
  have hw := weighted h2 hd hy ha hl h
  rw [sum_insert hne,card_empty,pow_zero,card_singleton,pow_one] at hw
  linarith

end Monitoring.Frontier