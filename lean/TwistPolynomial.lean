import TwistWeighted
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem subset_poly {D : Type*} [Fintype D] [DecidableEq D] (B : Finset D) (x : ℝ) :
    (∑ q : Finset D, if q ⊆ B then x^q.card else 0) = (1+x)^B.card := by
  have h : univ.filter (fun q : Finset D => q ⊆ B) = B.powerset := by
    ext q
    simp
  rw [← sum_filter, h]
  have g : (∏ _i ∈ B, (1+x)) = ∑ t ∈ B.powerset, ∏ _i ∈ t, x := by rw [prod_one_add]
  simpa using g.symm

theorem all_poly (D : Type*) [Fintype D] [DecidableEq D] (x : ℝ) :
    (∑ q : Finset D, x^q.card) = (1+x)^Fintype.card D := by
  simpa using subset_poly (univ : Finset D) x

omit [DecidableEq J] in
theorem event_poly (U : Oriented k) (Y : Matrix (Occ k) J ℂ) (x : ℝ) :
    (∑ q : Occ k, x^q.card * eventMass q U Y) =
      ∑ B : Occ k, (1+x)^B.card * Clip.probabilities U (Clip.normalize Y) B := by
  simp only [eventMass, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← subset_poly B, Finset.sum_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]

theorem generating_bound {K : Mat k} {t : Clip.Data k} {s a b : ℝ}
    (hK : K = (s : ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) J ℂ) {l : List (Fin k)}
    (hl : l.Nodup) (hu : l.toFinset = univ) (θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    probabilityWeight (K * X) *
      (∑ B : Occ k, (1+b*a*Real.sqrt (Real.cosh (4*θ)))^B.card *
        Clip.probabilities t.1 (Clip.normalize (K * X)) B) ≤
      (1+b)^k * totalCost K X l θ a := by
  have h : (∑ q : Occ k, b^q.card) = (1+b)^k := by simpa using all_poly (Fin k) b
  rw [← event_poly, ← h, Finset.mul_sum, Finset.sum_mul]
  refine sum_le_sum fun q _ => ?_
  have e := weighted_comparison hK X q.nodup_toList hl hu θ ha
  rw [Finset.toList_toFinset] at e
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (pow_nonneg hb q.card))
  rw [mul_pow, mul_pow]
  ring

end Monitoring.Twist
