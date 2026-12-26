import SearchFullLedger
import RawBook

/-! A restarted exploration yields the history used by the expected
row and single-leg theorems. The factors 20/21 undo the horizontal
and temporal charges of a signed block. -/
noncomputable section
namespace Monitoring
open MeasureTheory Finset Components
variable {C H D Ω : Type*} [Fintype H] {s : Finset C} {w : C → ℝ}

def Rooted.billing (r : Rooted H s w 1) : List H → H → ℝ
  | [] => r.first
  | a::l => r.price a l

theorem Rooted.billing_budget (r : Rooted H s w 1) : Budget r.billing := by
  constructor
  · intro l i
    cases l with
    | nil => exact r.nonneg i
    | cons a l => exact (r.budget a).nonneg l i
  intro l
  cases l with
  | nil => exact r.initial
  | cons a l => exact (r.budget a).total l

def Rooted.scale {B d : ℝ} (r : Rooted H s w B) (hd : 0 ≤ d) :
    Rooted H s (fun c => d*w c) (d*B) := by
  refine ⟨r.root,r.rest,fun i => d*r.first i,r.price,r.depth,
    fun i => mul_nonneg hd (r.nonneg _),?_,r.budget,r.bounded,r.done,?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left r.initial hd
  intro c hc
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.pay c hc) hd

omit [Fintype H] in
theorem discounts_equal (u : Finset H) (p : H → ℝ) (z q : ℝ) (k : H → ℕ) :
    (∏ i ∈ u, (p i * (z^k i*q))) =
      (∏ i ∈ u, p i) * (z ^ (∑ i ∈ u, k i) * q^u.card) := by
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]

variable [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {ξ : Measure Ω} {R z q : ℝ} {m : C → Finset H} {p : H → ℝ}
    {Y : C → Ω → Operator D}

def Rooted.records (r : Rooted H s (fun c => ∏ i ∈ m c, p i) 1)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hr : 0 ≤ R)
    (k : H → ℕ)
    (hy : ∀ c ∈ s, recordPrice ξ (Y c)
      ((∏ i ∈ m c, p i * (z^k i*q)) * R)) :
    Family C H D ξ z q R := by
  refine ⟨s,fun c => r.root c :: r.rest c,r.done,r.billing,r.billing_budget,
    fun c => ∑ i ∈ m c, k i,fun c => (m c).card,Y,fun c hc => (hy c hc).2.1,?_⟩
  intro c hc
  apply (hy c hc).2.2.trans
  rw [discounts_equal]
  apply mul_le_mul_of_nonneg_right _ hr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact r.pay c hc

end Monitoring