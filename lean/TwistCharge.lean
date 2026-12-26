import TwistOrigin

/-! A marked record can be estimated before any subsequent observations.
The charge at a zero-width interface is exactly zero. -/
noncomputable section
namespace Monitoring
open Matrix Finset MeasureTheory Real
variable {D Ω : Type*} [Fintype D] [MeasurableSpace Ω] {ξ : Measure Ω}

theorem entrywise.twin {A : Ω → DoubleOp D} {X : Ω → Operator D}
    (hA : entrywise A) (hX : entrywise X) :
    entrywise (fun ω => applyTwin (A ω) (X ω)) := by
  intro i j
  simp only [applyTwin,of_apply,mulVec,dotProduct,pairVec]
  exact Finset.measurable_sum _ fun z _ => (hA (i,j) z).mul (hX z.1 z.2)

variable [DecidableEq D] {X Y : Ω → Operator D} {a b : ℝ}

theorem recordPrice.dominate (hX : recordPrice ξ X b) (ha : 0 ≤ a)
    (hY : entrywise Y) (h : ∀ ω, schmidtSum (Y ω) ≤ a * schmidtSum (X ω)) :
    recordPrice ξ Y (a*b) := by
  have hm := hX.2.1.const_mul a
  have hi : Integrable (fun ω => schmidtSum (Y ω)) ξ := by
    apply hm.mono' (measurable_schmidt hY).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (schmidt_nonneg _)]
      exact h ω
  refine ⟨hY,hi,(integral_mono hi hm h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hX.2.2 ha

namespace Twist
variable {k M : ℕ} {J B : Type*} [Fintype J] [DecidableEq J]
    {Z : Ω → Twin k J}

def markFactor (θ : ℝ) (R : Occ k) : ℝ :=
  if R = ∅ then 0 else 2 * exp (2 * |θ| * R.card)

theorem markFactor_nonneg (θ : ℝ) (R : Occ k) : 0 ≤ markFactor θ R := by
  unfold markFactor
  split <;> positivity

theorem mark_estimate (θ : ℝ) (R : Occ k) (T : Twin k J) (h : ∀ i ∈ R, oddAt i T) :
    schmidtSum (applyTwin (markedOp θ (regionG J R)) T) ≤ markFactor θ R * schmidtSum T := by
  by_cases hr : R = ∅
  · subst R
    have hz : applyTwin (markedOp θ (regionG J (∅ : Occ k))) T = 0 := by
      ext x y
      simp [regionG,markedOp,applyTwin]
    simp [hz,schmidt_zero_matrix,markFactor]
  · simpa only [markFactor,if_neg hr] using real_cost R θ T h

theorem marked_price (θ : ℝ) (R : Occ k) (hZ : recordPrice ξ Z b)
    (h : ∀ ω, ∀ i ∈ R, oddAt i (Z ω)) :
    recordPrice ξ (fun ω => applyTwin (markedOp θ (regionG J R)) (Z ω))
      (markFactor θ R * b) :=
  hZ.dominate (markFactor_nonneg θ R) ((constant_entries _).twin hZ.1)
    (fun ω => mark_estimate θ R (Z ω) (h ω))

theorem Visits.factor (V : Visits k M B) (θ a b P : ℝ) :
    V.charge θ a b P = markFactor θ (V.odd V.narrow) *
      (P * (exp (-a)^V.horizontal * exp (-b)^V.vertical)) := by
  simp only [Visits.charge,markFactor,Visits.width,card_eq_zero]
  split <;> simp_all

end Twist
end Monitoring
