import Monitoring.ExteriorMean

open Finset Real
noncomputable section
namespace Monitoring

/-- After requiring every selected mode to be empty in copy two,
    u and v are the two norm tests on the whole vector. a and b are
    the remaining norms after requiring full occupation in copy one.
    The two opposite exponentials are inverse adjoints, supplying cs. -/
theorem opposite_signs {p q a b u v c : ℝ}
    (hp : 0 ≤ p) (empty : p ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (pos : c^2 * a^2 ≤ u^2) (neg : c^2 * b^2 ≤ v^2)
    (cs : p*q ≤ a*b) :
    p*c ≤ (u+v)/2 := by
  have pu : c*a ≤ u := le_of_sq_le_sq (by rw [mul_pow]; exact pos) hu
  have nv : c*b ≤ v := le_of_sq_le_sq (by rw [mul_pow]; exact neg) hv
  have pa : p ≤ (a+b)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left empty hp, sq_nonneg (a-b)]
  linarith [mul_le_mul_of_nonneg_left pa hc]

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] {r c d y : ℝ}
  {p : Finset ι → ℝ} {Y : Finset m → ℝ}

def contained (p : Finset ι → ℝ) (J : Finset ι) :=
  ∑ B : Finset ι with J ⊆ B, p B

theorem occupied_generating (p : Finset ι → ℝ) (x : ℝ) :
    tilted p (1+x) = tilted (contained p) x := by
  classical
  unfold tilted contained
  simp only [sum_filter]
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset ι))) (t := univ)]
  apply sum_congr rfl
  intro B _
  have h := prod_one_add (f := fun _ : ι => x) B
  simp only [prod_const] at h
  rw [h, mul_sum]
  conv_lhs =>
    arg 1
    rw [show B.powerset = univ.filter (fun J : Finset ι => J ⊆ B) by
      ext; simp]
  rw [sum_filter]
  exact sum_congr rfl fun _ _ => by simp [ite_mul]

theorem fixed_words (hr : 0 ≤ r) (nonneg : ∀ I, 0 ≤ Y I)
    (k : ℕ) (comp : y ≤ ∑ I : Finset m with I.card = k, Y I) :
    y*r^k ≤ tilted Y r := by
  calc
    _ ≤ (∑ I : Finset m with I.card = k, Y I)*r^k :=
      mul_le_mul_of_nonneg_right comp (pow_nonneg hr _)
    _ = ∑ I : Finset m with I.card = k, Y I*r^I.card := by
      rw [sum_mul]
      exact sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
       (fun I _ _ => mul_nonneg (nonneg I) (pow_nonneg hr _))

theorem compare_vectors (hr : 0 < r) (hc : 0 < c)
    (nonneg : ∀ I, 0 ≤ Y I)
    (test : ∀ J, d * contained p J * c^J.card ≤ ∑ I : Finset m with I.card = J.card, Y I) :
    d * tilted p (1+r⁻¹) ≤ (1+1/(c*r^2))^Fintype.card ι * tilted Y r := by
  rw [occupied_generating, ← tilt_uniform ι]
  unfold tilted
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro J _
  have a := fixed_words hr.le nonneg J.card (test J)
  have h : 0 ≤ (1/(c*r^2))^J.card := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by simpa using h :
    0 ≤ 1*(1/(c*r^2))^J.card))
  apply le_of_eq
  simp only [one_mul, one_div, inv_pow, mul_pow, pow_right_comm r 2 J.card]
  field_simp
  ring

end Monitoring
