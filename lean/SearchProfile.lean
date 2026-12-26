import SearchSigned
import BondParitySum

/-! For one fixed horizontal set sum over its sign profiles after
counting the allowed labels within each profile. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Bond
variable {E V H : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {t : Finset E} {R z d r : ℝ} {m : ℕ} {p : H → ℝ}

def signedRate (edge sig : H → Finset E) (z d r R : ℝ) (i : H) : ℝ :=
  r * (if edge i = ∅ then d else z ^ (edge i).card * Bond.profile (sig i) (edge i) R)

theorem Signed.by_edge (h : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hr : 1 < R) (hz : 0 ≤ z) (hu : 0 ≤ r)
    (ht : ∀ i ∈ T, edge i = t) (ht' : t ≠ ∅)
    (hm : m = 2 ∨ (m = 1 ∧ Fixed v T edge sig mask))
    (hp : ∀ i ∈ T, p i ≤ signedRate edge sig z d r R i) :
    ∑ i ∈ T, p i ≤ r * (m * ((2*z)/(R-1)) ^ t.card) := by
  have he : ∀ i ∈ T, sig i ∈ t.powerset := by
    intro i hi
    rw [← ht i hi]
    exact mem_powerset.mpr (h.support i hi)
  rw [← sum_fiberwise_of_maps_to he p]
  calc
    _ ≤ ∑ s ∈ t.powerset, (m:ℝ)*2^t.card * (r * (z^t.card * Bond.profile s t R)) := by
      refine sum_le_sum fun s _ => ?_
      let S := T.filter (fun i => sig i = s)
      have hs : S ⊆ T := filter_subset _ _
      have hs' : ∀ i ∈ S, sig i = s := fun _ hi => (mem_filter.mp hi).2
      have hf := (h.restrict hs).count h₂ (fun i hi => ht i (hs hi)) hs'
      have hc : S.card ≤ m*2^t.card := by
        rcases hm with rfl|⟨rfl,hf'⟩
        · exact hf.1
        rw [one_mul]
        exact hf.2 (hf'.restrict hs)
      have hq := Bond.profile_nonneg s t hr
      calc
        _ ≤ ∑ _i ∈ S, r*(z^t.card*Bond.profile s t R) := by
          exact sum_le_sum fun i hi => by
            simpa only [signedRate,ht i (hs hi),if_neg ht',hs' i hi] using hp i (hs hi)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by
      simp only [← mul_sum,Bond.profile_total t hr,div_eq_mul_inv,mul_pow]
      ring

variable [Fintype E] {Δ : ℕ} {A : ℝ}

theorem Signed.horizontal (h : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hr : 1 < R) (hz : 0 ≤ z) (hu : 0 ≤ r)
    (ha : 1 ≤ A) (hl : (1+((2*z)/(R-1))*A)^Δ ≤ A)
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
  have hw := weighted_nonempty h₂ hd hy ha hl hc he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg m)) hu)
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem edge hi) p,mul_sum,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hs := filter_subset (fun i => edge i = t) T
  have ht' : t ≠ ∅ := by rintro rfl; exact he ht
  apply (h.restrict hs).by_edge h₂ hr hz hu (fun _ hi => (mem_filter.mp hi).2) ht'
  · exact hm.imp_right (fun hh => ⟨hh.1,hh.2.restrict hs⟩)
  · exact fun i hi => hp i (hs hi)

end Monitoring.Frontier