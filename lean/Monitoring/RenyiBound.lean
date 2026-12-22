import Monitoring.RenyiScalar
/-! Finite spectra at every order at least one half, including the von Neumann limit. -/
noncomputable section
namespace Monitoring
open Finset Real
variable {D : Type*} [Fintype D] {p : D → ℝ} {a z : ℝ}

def spectralRenyi (a : ℝ) (p : D → ℝ) :=
  if a = 1 then -(∑ i, p i * log (p i)) else log (∑ i, (p i)^a) / (1-a)

theorem positive_coordinate (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1) :
    ∃ i, 0 < p i := by
  by_contra! h
  have hh := sum_eq_zero (s:=univ) (fun i _ => le_antisymm (h i) (hp i))
  exact zero_ne_one (hh.symm.trans hu)

theorem root_sum_pos (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1) :
    0 < ∑ i, Real.sqrt (p i) := by
  obtain ⟨i,hi⟩ := positive_coordinate hp hu
  exact sum_pos' (fun j _ => Real.sqrt_nonneg (p j)) ⟨i,mem_univ _,Real.sqrt_pos.mpr hi⟩

theorem power_sum_pos (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1) (a : ℝ) :
    0 < ∑ i, (p i)^a := by
  obtain ⟨i,hi⟩ := positive_coordinate hp hu
  exact sum_pos' (fun j _ => rpow_nonneg (hp j) a)
    ⟨i,mem_univ _,Real.rpow_pos_of_pos hi a⟩

theorem scaled_tangents (hu : ∑ i, p i = 1)
    (hz : 0 < z) (hs : ∑ i, Real.sqrt (p i) = z) (a : ℝ) :
    (∑ i, tangentHalf a (z^2 * p i)) = z^2 := by
  have h : (∑ i, Real.sqrt (z^2 * p i)) = z^2 := by
    simp_rw [Real.sqrt_mul (sq_nonneg z),Real.sqrt_sq hz.le]
    rw [← mul_sum,hs,pow_two]
  simp only [tangentHalf,sum_add_distrib,← mul_sum,sum_sub_distrib,h,hu,mul_one]
  ring

theorem entropy_one (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1)
    (hz : 0 < z) (hs : ∑ i, Real.sqrt (p i) = z) :
    -(∑ i, p i * log (p i)) ≤ 2 * log z := by
  have h (i : D) : 2*(z^2*p i - z*Real.sqrt (p i)) ≤
      z^2*(p i * log (p i)) + z^2*(2*log z)*p i := by
    rcases (hp i).eq_or_lt with he | he
    · simp [← he]
    have g := tangent_log (mul_nonneg (sq_nonneg z) (hp i))
    rw [sqrt_mul (sq_nonneg z),sqrt_sq hz.le,log_mul (by positivity) he.ne',log_pow] at g
    norm_num at g
    linarith
  have h' := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
      hu,hs] at h'
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  linarith

theorem renyi_le_half (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1)
    (ha : 1/2 ≤ a) : spectralRenyi a p ≤ 2 * log (∑ i, Real.sqrt (p i)) := by
  let z := ∑ i, Real.sqrt (p i)
  have hz : 0 < z := root_sum_pos hp hu
  have hr := scaled_tangents hu hz rfl a
  have hy (i : D) : 0 ≤ z^2 * p i := mul_nonneg (sq_nonneg z) (hp i)
  have h : (∑ i, (z^2 * p i)^a) = (z^2)^a * ∑ i, (p i)^a := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_rpow (sq_nonneg _) (hp i)
  have hs := power_sum_pos hp hu a
  have ht : 0 < (z^2)^a := by positivity
  change spectralRenyi a p ≤ 2 * log z
  rcases lt_trichotomy a 1 with he | he | he
  · rw [spectralRenyi,if_neg he.ne,div_le_iff₀ (sub_pos.mpr he)]
    have h' : (z^2)^a * (∑ i, (p i)^a) ≤ z^2 := by
      rw [← h]
      exact (sum_le_sum (fun i _ => tangent_small ha he.le (hy i))).trans_eq hr
    have g := log_le_log (mul_pos ht hs) h'
    rw [log_mul ht.ne' hs.ne',log_rpow (by positivity),log_pow] at g
    norm_num at g
    linarith
  · rw [spectralRenyi,if_pos he]
    exact entropy_one hp hu hz rfl
  · rw [spectralRenyi,if_neg he.ne',div_le_iff_of_neg (sub_neg.mpr he)]
    have h' : z^2 ≤ (z^2)^a * (∑ i, (p i)^a) := by
      rw [← h]
      exact hr.symm.trans_le (sum_le_sum fun i _ => tangent_large he.le (hy i))
    have g := log_le_log (show 0 < z^2 by positivity) h'
    rw [log_mul ht.ne' hs.ne',log_rpow (by positivity),log_pow] at g
    norm_num at g
    linarith

end Monitoring
