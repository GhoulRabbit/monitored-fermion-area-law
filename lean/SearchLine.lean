import SearchFirst
import SearchCharge

noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {m : ℕ} {A R z d r : ℝ} {p : H → ℝ}

theorem Signed.at_low (h : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ 2)
    (hr : 1 < R) (hz : 0 ≤ z) (hu : 0 ≤ r)
    (hy' : 2*z/(R-1) < 1) (hA : 1/(1-2*z/(R-1))^2 ≤ A)
    (hne : ∀ i ∈ T, edge i ≠ ∅)
    (hm : m = 2 ∨ (m = 1 ∧ Fixed v T edge sig mask))
    (hp : ∀ i ∈ T, p i ≤ signedRate edge sig z d r R i) :
    ∑ i ∈ T, p i ≤ r * (m * (A-1)) := by
  have he : ∅ ∉ T.image edge := by
    intro hh
    obtain ⟨i,hi,hg⟩ := mem_image.mp hh
    exact hne i hi hg
  have hc : ∀ t ∈ T.image edge, Reached ends {v} t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact h.reaches i hi
  have hy : 0 ≤ 2*z/(R-1) := div_nonneg (by positivity) (by linarith)
  have hw := (degree_two_nonempty h₂ hd hy hy' hc he).trans (sub_le_sub_right hA 1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg m)) hu)
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem edge hi) p,mul_sum,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hs := filter_subset (fun i => edge i = t) T
  have ht' : t ≠ ∅ := by rintro rfl; exact he ht
  apply (h.restrict hs).by_edge h₂ hr hz hu (fun _ hi => (mem_filter.mp hi).2) ht'
  · exact hm.imp_right (fun hh => ⟨hh.1,hh.2.restrict hs⟩)
  · exact fun i hi => hp i (hs hi)

theorem Signed.entry_line (h : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ 2)
    (hr : 1 < R) (hz : 0 ≤ z) (hu : 0 ≤ r) (hd' : 0 ≤ d)
    (hy' : 2*z/(R-1) < 1) (hA : 1/(1-2*z/(R-1))^2 ≤ A)
    (hf : Fixed v T edge sig mask)
    (hp : ∀ i ∈ T, p i ≤ signedRate edge sig z d r R i) :
    ∑ i ∈ T, p i ≤ r * (d+(A-1)) := by
  let S := T.filter (fun i => edge i = ∅)
  let U := T.filter (fun i => ¬edge i = ∅)
  have hs : S ⊆ T := filter_subset _ _
  have hu' : U ⊆ T := filter_subset _ _
  have hs' : ∀ i ∈ S, edge i = ∅ := fun _ hi => (mem_filter.mp hi).2
  have he : ∀ i ∈ S, sig i = ∅ := by
    intro i hi
    have hh := h.support i (hs hi)
    rw [hs' i hi] at hh
    exact subset_empty.mp hh
  have hc := ((h.restrict hs).count h₂ hs' he).2 (hf.restrict hs)
  simp only [card_empty,pow_zero] at hc
  have hh := (h.restrict hu').at_low (m:=1) h₂ hd hr hz hu hy' hA
    (fun _ hi => (mem_filter.mp hi).2) (.inr ⟨rfl,hf.restrict hu'⟩) (fun i hi => hp i (hu' hi))
  rw [Nat.cast_one,one_mul] at hh
  rw [← sum_filter_add_sum_filter_not T (fun i => edge i = ∅),mul_add]
  refine add_le_add ?_ hh
  calc
    _ ≤ ∑ _i ∈ S, r*d := sum_le_sum fun i hi => by
      simpa only [signedRate,hs' i hi,if_true] using hp i (hs hi)
    _ ≤ r*d := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg hu hd') (by exact_mod_cast hc)

end Monitoring.Frontier