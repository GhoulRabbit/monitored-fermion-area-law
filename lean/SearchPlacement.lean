import SearchVertices
import SearchLabels
import SearchRates

/-! Sum over all blocks meeting a specified port or crossing. Each
fiber has a fixed horizontal edge set and is indexed by its two rows
of vertical labels in the specified layer. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge : H → Finset E}
    {labels : H → Finset (V × Bool)} {a : V × Bool}

structure Placement (ends : E → Finset V) (v : V) (T : Finset H)
    (edge : H → Finset E) (labels : H → Finset (V × Bool)) : Prop where
  reaches : ∀ i ∈ T, Reached ends {v} (edge i)
  inside : ∀ i ∈ T, labels i ⊆ ({v} ∪ (edge i).biUnion ends) ×ˢ univ
  even : ∀ i ∈ T, Even (labels i).card
  unique : Set.InjOn (fun i => (edge i,labels i)) ↑T

theorem Placement.restrict {U : Finset H}
    (h : Placement ends v T edge labels) (hu : U ⊆ T) : Placement ends v U edge labels :=
  ⟨fun i hi => h.reaches i (hu hi),fun i hi => h.inside i (hu hi),
    fun i hi => h.even i (hu hi),h.unique.mono hu⟩

theorem Placement.count (h : Placement ends v T edge labels)
    (h2 : ∀ e, (ends e).card ≤ 2) {t : Finset E}
    (ht : ∀ i ∈ T, edge i = t) :
    T.card ≤ 2*4^t.card ∧ (∀ a, (∀ i ∈ T, a ∈ labels i) → T.card ≤ 4^t.card) := by
  rcases T.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨i,hi⟩ := hn
  have hr := h.reaches i hi
  rw [ht i hi] at hr
  have hs : ∀ j ∈ T, labels j ⊆ ({v} ∪ t.biUnion ends) ×ˢ univ := by
    intro j hj
    rw [← ht j hj]
    exact h.inside j hj
  have inj : Set.InjOn labels ↑T := by
    intro j hj k hk he
    exact h.unique hj hk (Prod.ext ((ht j hj).trans (ht k hk).symm) he)
  exact ⟨Search.crossing_labels hs inj h.even (hr.ports h2),
    fun _ ha => Search.entry_labels hs inj h.even (hr.ports h2) ha⟩

variable [Fintype E] {Δ : ℕ} {A z : ℝ} {m : ℕ}

theorem Placement.nonempty_sum (h : Placement ends v T edge labels)
    (h2 : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hz : 0 ≤ z) (ha : 1 ≤ A) (hl : (1+4*z*A)^Δ ≤ A)
    (hne : ∀ i ∈ T, edge i ≠ ∅)
    (count : ∀ t ∈ T.image edge, (T.filter (fun i => edge i = t)).card ≤ m * 4^t.card) :
    ∑ i ∈ T, z ^ (edge i).card ≤ m * (A-1) := by
  have he : ∅ ∉ T.image edge := by
    intro hh
    obtain ⟨i,hi,hg⟩ := mem_image.mp hh
    exact hne i hi hg
  have hr : ∀ t ∈ T.image edge, Reached ends {v} t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact h.reaches i hi
  have ht := weighted_nonempty h2 hd (show 0 ≤ 4*z by positivity) ha hl hr he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m))
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem edge hi)
    (fun i => z ^ (edge i).card), mul_sum]
  refine sum_le_sum fun t hs => ?_
  calc
    _ = ∑ _i ∈ T.filter (fun i => edge i = t), z ^ t.card :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = ((T.filter (fun i => edge i = t)).card:ℝ) * z ^ t.card := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ((m * 4^t.card : ℕ) : ℝ) * z ^ t.card :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count t hs)) (pow_nonneg hz _)
    _ = _ := by push_cast; rw [mul_pow,mul_assoc]

end Monitoring.Frontier