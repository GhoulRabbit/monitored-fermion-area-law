import TwistFixed

noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

def wordCost (K : Mat k) (X : Matrix (Occ k) J ℂ) (l : List (Fin k)) (θ : ℝ)
    (I : Index k) : ℝ :=
  schmidtSum (boost θ l (join (K * X) (K * (word I * X))))

def meanCost (K : Mat k) (X : Matrix (Occ k) J ℂ) (l : List (Fin k)) (θ : ℝ)
    (I : Index k) : ℝ :=
  (wordCost K X l θ I + wordCost K X l (-θ) I) / 2

theorem one_sign (K : Mat k) (X : Matrix (Occ k) J ℂ) (P : Oriented k)
    {r l : List (Fin k)} (hr : r.Nodup) (hl : l.Nodup) (θ : ℝ) :
    schmidtSum (boost θ l (join (K * X) (K * (eraseModes P r * X)))) ≤
      ∑ I : Index k with r.length = I.card, wordCost K X l θ I := by
  unfold wordCost
  simp_rw [← flow_real θ l hl]
  exact fixed_cost (inputMap _ K X) P r hr

theorem fixed_comparison {K : Mat k} {t : Clip.Data k} {s : ℝ}
    (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {r l : List (Fin k)} (hr : r.Nodup)
    (hl : l.Nodup) (hu : l.toFinset = univ) (θ : ℝ) :
    probabilityWeight (K * X) * eventMass r.toFinset t.1 (K * X) *
      Real.sqrt (Real.cosh (4*θ))^r.toFinset.card ≤
      ∑ I : Index k with r.toFinset.card = I.card, meanCost K X l θ I := by
  refine (physical_schmidt hK X hr hl hu θ).trans ?_
  simp only [meanCost, List.toFinset_card_of_nodup hr, ← Finset.sum_div,
    Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (one_sign K X _ hr hl θ)
    (one_sign K X _ hr hl (-θ))) (by norm_num)

def totalCost (K : Mat k) (X : Matrix (Occ k) J ℂ) (l : List (Fin k)) (θ a : ℝ) :=
  ∑ I : Index k, a^I.card * meanCost K X l θ I

theorem weighted_comparison {K : Mat k} {t : Clip.Data k} {s a : ℝ}
    (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {r l : List (Fin k)} (hr : r.Nodup)
    (hl : l.Nodup) (hu : l.toFinset = univ) (θ : ℝ) (ha : 0 ≤ a) :
    a^r.toFinset.card * (probabilityWeight (K * X) * eventMass r.toFinset t.1 (K * X) *
      Real.sqrt (Real.cosh (4*θ))^r.toFinset.card) ≤ totalCost K X l θ a := by
  refine (mul_le_mul_of_nonneg_left (fixed_comparison hK X hr hl hu θ)
    (pow_nonneg ha _)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun I : Index k => r.toFinset.card = I.card) univ) ?_ :
    (∑ I : Index k with r.toFinset.card = I.card, a^I.card * meanCost K X l θ I) ≤
      totalCost K X l θ a)
  · exact sum_congr rfl fun I hi => by rw [(mem_filter.mp hi).2]
  · intro I _ _
    exact mul_nonneg (pow_nonneg ha _) (div_nonneg
      (add_nonneg (schmidt_nonneg _) (schmidt_nonneg _)) (by norm_num))

end Monitoring.Twist
