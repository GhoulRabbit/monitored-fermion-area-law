import SearchPlacement

/-! Local exploration prices, including a zero-bond singleton. The
bound with no prescribed vertical label starts the crossing count. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge : H → Finset E}
    {labels : H → Finset (V × Bool)} {a : V × Bool}
    [Fintype E] {Δ : ℕ} {A z d r : ℝ} {p : H → ℝ}

def blockRate (edge : H → Finset E) (z d r : ℝ) (i : H) : ℝ :=
  r * (if edge i = ∅ then d else z ^ (edge i).card)

theorem Placement.entry_sum (h : Placement ends v T edge labels)
    (h2 : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hz : 0 ≤ z) (ha : 1 ≤ A) (hl : (1+4*z*A)^Δ ≤ A)
    (hd' : 0 ≤ d) (hr : 0 ≤ r)
    (hv : ∀ i ∈ T, a ∈ labels i)
    (hp : ∀ i ∈ T, p i ≤ blockRate edge z d r i) :
    ∑ i ∈ T, p i ≤ r * (d+(A-1)) := by
  let S := T.filter (fun i => edge i = ∅)
  let U := T.filter (fun i => ¬edge i = ∅)
  have hs : S ⊆ T := filter_subset _ _
  have hu : U ⊆ T := filter_subset _ _
  have hs' : ∀ i ∈ S, edge i = ∅ := fun _ hi => (mem_filter.mp hi).2
  have hu' : ∀ i ∈ U, edge i ≠ ∅ := fun _ hi => (mem_filter.mp hi).2
  have hc := ((h.restrict hs).count h2 hs').2 a (fun i hi => hv i (hs hi))
  simp only [card_empty,pow_zero] at hc
  have hm := (h.restrict hu).nonempty_sum (m:=1) h2 hd hz ha hl hu' (by
    intro t _
    rw [one_mul]
    have hh := h.restrict ((filter_subset (fun i => edge i = t) U).trans hu)
    exact (hh.count h2 (fun _ hi => (mem_filter.mp hi).2)).2 a
      (fun i hi => hv i (hu (mem_filter.mp hi).1)))
  rw [Nat.cast_one,one_mul] at hm
  rw [← sum_filter_add_sum_filter_not T (fun i => edge i = ∅), mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _i ∈ S, r*d := sum_le_sum fun i hi => by
        simpa only [blockRate,hs' i hi,if_true] using hp i (hs hi)
      _ ≤ r*d := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (mul_nonneg hr hd') (by exact_mod_cast hc)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hr)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      simpa only [blockRate,if_neg (hu' i hi)] using hp i (hu hi)

theorem Placement.crossing_sum (h : Placement ends v T edge labels)
    (h2 : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hz : 0 ≤ z) (ha : 1 ≤ A) (hl : (1+4*z*A)^Δ ≤ A)
    (hr : 0 ≤ r)
    (hne : ∀ i ∈ T, edge i ≠ ∅)
    (hp : ∀ i ∈ T, p i ≤ blockRate edge z d r i) :
    ∑ i ∈ T, p i ≤ r * (2*(A-1)) := by
  have hm := h.nonempty_sum (m:=2) h2 hd hz ha hl hne (by
    intro t _
    have hh := h.restrict (filter_subset (fun i => edge i = t) T)
    exact (hh.count h2 (fun _ hi => (mem_filter.mp hi).2)).1)
  norm_num at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hr)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    simpa only [blockRate,if_neg (hne i hi)] using hp i hi

end Monitoring.Frontier