import Monitoring.Marks

open Real Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {a b u d' : ℝ} {M m k d : ℕ}

/-- Every time slice of a marked component has at least d entries.
    pay is the cost after inserting the real exponential at a thinnest
    interface. a and b are the logarithmic horizontal and vertical
    discounts, respectively. -/
theorem thin_cost (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (hd : 1 ≤ d) (span : M*d ≤ k+m) (price : 0 ≤ d') :
    2*exp (M*u/2*d)*(d' * (exp (-a)^k * exp (-b)^m)) ≤
      2*exp (-(M:ℝ)*u/2)*d' := by
  have size : (M:ℝ)*d ≤ (k:ℝ)+m := by exact_mod_cast span
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have charged : (M:ℝ)*d*u ≤ (k:ℝ)*a + (m:ℝ)*b := by
    apply (mul_le_mul_of_nonneg_right size hu).trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  have bd : (M:ℝ)*u/2*d + (k*(-a)+m*(-b)) ≤ -(M:ℝ)*u/2 := by
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0:ℝ) ≤ M*u)]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  calc
    _ = 2 * exp (M*u/2*d + (k*(-a)+m*(-b))) * d' := by simp only [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr bd) (by norm_num)) price

variable {Ω C H : Type*} [MeasurableSpace Ω] [Fintype H] [Inhabited H]
  {s : Finset C} {w P : C → ℝ}
  {A : Finset ℕ} {T : Ω → ℝ} {ξ : Measure Ω}

/-- This theorem starts with the grouped two-copy expansion, a
    single prescribed source for each component and an exploration
    stopped at the temporal boundary. -/
theorem real_transport (D : Marks s w ξ T)
    (nonneg : ∀ c ∈ s, 0 ≤ w c) (pos : ∀ c ∈ s, 0 ≤ P c)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (src k m d : C → ℕ)
    (hit : ∀ c ∈ s, src c ∈ A)
    (occ : ∀ c ∈ s, 1 ≤ d c)
    (span : ∀ c ∈ s, M*d c ≤ k c + m c)
    (roots : ∀ i ∈ A, Rooted H (s.filter (fun x => src x = i)) P 1)
    (pay : ∀ c ∈ s, w c ≤ 2*exp (M*u/2*d c)*
      (P c * (exp (-a)^k c * exp (-b)^m c))) :
    (∫ ω, T ω ∂ξ) ≤ exp (2*A.card*exp (-(M:ℝ)*u/6)^3) := by
  have h : ∑ c ∈ s, P c ≤ (A.card : ℝ) := by
    simpa only [mul_one] using sum_per_source A src hit (fun i hi => (roots i hi).bound)
  apply D.estimate nonneg
  calc
    _ ≤ ∑ c ∈ s, 2*exp (-(M:ℝ)*u/2)*P c :=
      sum_le_sum (fun c hc => (pay c hc).trans
        (thin_cost hu ha hb (occ c hc) (span c hc) (pos c hc)))
    _ ≤ 2*exp (-(M:ℝ)*u/2)*A.card := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, show ↑(3:ℕ)*(-(M:ℝ)*u/6) = -(M:ℝ)*u/2 by ring]
      ring

end Monitoring
