import SearchWeighted

/-! After the root, each available vertex has an incident edge that
has already been processed. Its remaining branching bound is Δ−1.
For Δ=2 this gives the exact infinite-line series (1-y)⁻², even
allowing cycles. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {s : Finset V} {v : V} {t b : Finset E}
    {T : Finset (Finset E)} {n Δ : ℕ} {y A : ℝ}

def Processed (ends : E → Finset V) (s : Finset V) (T : Finset (Finset E)) :=
  ∀ x ∈ s, ∃ e ∈ incident ends x, ∀ t ∈ T, e ∉ t

omit [DecidableEq E] in
theorem Processed.restrict {U : Finset (Finset E)}
    (h : Processed ends s T) (hu : U ⊆ T) : Processed ends s U := by
  intro x hx
  obtain ⟨e,he,ht⟩ := h x hx
  exact ⟨e,he,fun t h' => ht t (hu h')⟩

theorem processed_next (h : Processed ends (s.erase v) T) (b : Finset E) :
    Processed ends (after ends s v b) (T.image (fun t => t \ b)) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨e,he,ht⟩ := h x hx
    refine ⟨e,he,?_⟩
    intro r hr
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hr
    exact fun hm => ht t ht' (mem_sdiff.mp hm).1
  obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hx
  refine ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hx').2⟩,?_⟩
  intro r hr
  obtain ⟨t,_,rfl⟩ := mem_image.mp hr
  exact fun hm => (mem_sdiff.mp hm).2 he

theorem selected_next (h2 : ∀ e, (ends e).card ≤ 2) (hy : 0 ≤ y) (ha : 1 ≤ A)
    (hv : v ∈ s) (hc : ∀ t ∈ T, Reached ends s t)
    (hr : ∀ t ∈ T, s.card+t.card ≤ n+1)
    (hb : ∀ t ∈ T, batch ends v t = b)
    (hh : Processed ends (s.erase v) T)
    (ih : ∀ (s' : Finset V) (S : Finset (Finset E)),
      Processed ends s' S → (∀ t ∈ S, Reached ends s' t) → (∀ t ∈ S, s'.card + t.card ≤ n) →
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
    apply ih _ _ (processed_next hh b)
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

theorem weighted_next (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ+1)
    (hy : 0 ≤ y) (ha : 1 ≤ A) (hl : (1+y*A)^Δ ≤ A)
    (hh : Processed ends s T)
    (hc : ∀ t ∈ T, Reached ends s t) :
    ∑ t ∈ T, y^t.card ≤ A^s.card := by
  have ha0 : 0 ≤ A := le_trans zero_le_one ha
  suffices ∀ (n : ℕ) (u : Finset V) (U : Finset (Finset E)),
      Processed ends u U → (∀ t ∈ U, Reached ends u t) → (∀ t ∈ U, u.card + t.card ≤ n) →
      ∑ t ∈ U, y^t.card ≤ A^u.card by
    exact this (s.card+Fintype.card E) s T hh hc
      (fun t _ => Nat.add_le_add_left (card_le_univ _) _)
  intro n
  induction n with
  | zero =>
    intro u U hu' hu hn
    rcases U.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty]; positivity
    obtain ⟨t,ht⟩ := ne
    have := hn t ht
    have he : u = ∅ := card_eq_zero.mp (by omega)
    subst u
    simpa only [card_empty,pow_zero] using no_start_bound hu hy
  | succ n ih =>
    intro u U hu' hu hn
    rcases u.eq_empty_or_nonempty with rfl|ne
    · simpa only [card_empty,pow_zero] using no_start_bound hu hy
    obtain ⟨x,hx⟩ := ne
    obtain ⟨e,he,hforbid⟩ := hu' x hx
    let avail := (incident ends x).erase e
    have he' : avail.card ≤ Δ := by
      unfold avail
      rw [card_erase_of_mem he]
      have := hd x
      omega
    have hm : ∀ t ∈ U, batch ends x t ∈ avail.powerset := by
      intro t ht
      apply mem_powerset.mpr
      intro a ha'
      have heq : a ≠ e := by rintro rfl; exact hforbid t ht (mem_filter.mp ha').1
      exact mem_erase.mpr ⟨heq,batch_inside _ _ _ ha'⟩
    rw [← sum_fiberwise_of_maps_to hm (fun t => y^t.card)]
    calc
      _ ≤ ∑ b ∈ avail.powerset, A^(u.card-1) * (y*A)^b.card := by
        refine sum_le_sum fun b _ => selected_next h2 hy ha hx
          (fun t h => hu t (mem_filter.mp h).1) (fun t h => hn t (mem_filter.mp h).1)
          (fun _ h => (mem_filter.mp h).2) ?_ ih
        exact fun a ha' => (hu'.restrict (filter_subset _ _)) a (mem_erase.mp ha').2
      _ = A^(u.card-1) * (1+y*A)^avail.card := by
        rw [← mul_sum]
        congr 1
        symm
        simpa only [prod_const] using prod_one_add (f:=fun _ => y*A) avail
      _ ≤ A^(u.card-1) * A := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀
          (show 1 ≤ 1+y*A by linarith [mul_nonneg hy ha0]) he').trans hl)
          (pow_nonneg ha0 _)
      _ = A^u.card := by
        rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]


end Monitoring.Frontier