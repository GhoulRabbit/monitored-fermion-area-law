import SearchProcessed

/-! A single root has all of its incident edges available. After the
first batch, each residual frontier vertex has a processed edge. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset (Finset E)}
    {Δ : ℕ} {y A : ℝ}

theorem weighted_root (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ+1)
    (hy : 0 ≤ y) (ha : 1 ≤ A) (hl : (1+y*A)^Δ ≤ A)
    (hc : ∀ t ∈ T, Reached ends {v} t) :
    ∑ t ∈ T, y^t.card ≤ (1+y*A)^(Δ+1) := by
  have hm : ∀ t ∈ T, batch ends v t ∈ (incident ends v).powerset :=
    fun _ _ => mem_powerset.mpr (batch_inside _ _ _)
  rw [← sum_fiberwise_of_maps_to hm (fun t => y^t.card)]
  calc
    _ ≤ ∑ b ∈ (incident ends v).powerset, A^(({v}:Finset V).card-1) * (y*A)^b.card := by
      refine sum_le_sum fun b _ => selected_next (n:=Fintype.card E) h2 hy ha
        (mem_singleton_self v) (fun t h => hc t (mem_filter.mp h).1) ?_
        (fun _ h => (mem_filter.mp h).2) ?_ ?_
      · intro t _
        rw [card_singleton,add_comm]
        exact Nat.add_le_add_right (card_le_univ _) _
      · intro x hx
        simp at hx
      · exact fun s S hs' hs _ => weighted_next h2 hd hy ha hl hs' hs
    _ = (1+y*A)^(incident ends v).card := by
      simp only [card_singleton,Nat.sub_self,pow_zero,one_mul]
      symm
      simpa only [prod_const] using prod_one_add (f:=fun _ => y*A) (incident ends v)
    _ ≤ (1+y*A)^(Δ+1) :=
      pow_le_pow_right₀ (by linarith [mul_nonneg hy (zero_le_one.trans ha)]) (hd v)

theorem degree_two_weight (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ 2)
    (hy : 0 ≤ y) (hy' : y < 1) (hc : ∀ t ∈ T, Reached ends {v} t) :
    ∑ t ∈ T, y^t.card ≤ 1/(1-y)^2 := by
  have hden : 0 < 1-y := sub_pos.mpr hy'
  have ha : 1 ≤ 1/(1-y) := (le_div_iff₀ hden).mpr (by linarith)
  have he : 1 + y*(1/(1-y)) = 1/(1-y) := by field_simp
  have hh := weighted_root (Δ:=1) h2 hd hy ha (by rw [pow_one,he]) hc
  rw [he,div_pow,one_pow] at hh
  exact hh

theorem degree_two_nonempty (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ 2)
    (hy : 0 ≤ y) (hy' : y < 1) (hc : ∀ t ∈ T, Reached ends {v} t) (hne : ∅ ∉ T) :
    ∑ t ∈ T, y^t.card ≤ 1/(1-y)^2-1 := by
  have h : ∀ t ∈ insert ∅ T, Reached ends {v} t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact fun u hu => False.elim (hu.2 (empty_subset u))
    exact hc _ ht
  have hw := degree_two_weight h2 hd hy hy' h
  rw [sum_insert hne,card_empty,pow_zero] at hw
  linarith

end Monitoring.Frontier