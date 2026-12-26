import TwistBundle

/-! Transport the marks already inserted, then add the marks assigned
to the next cut. The insertion order does not restrict the component list. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset
variable {k : ℕ} {J C : Type*} [DecidableEq J] [Fintype J] [DecidableEq C]

theorem mark_commute (θ : ℝ) (R S : Occ k) :
    Commute (markedOp θ (regionG J R)) (markedOp θ (regionG J S)) := by
  have h : travels (regionG J S) (regionG J S) (regionG J R) := (region_commute S R).eq
  have g : travels (regionG J R) (regionG J R) (markedOp θ (regionG J S)) :=
    (travels_mark h θ).symm
  exact travels_mark g θ

theorem mark_bundle (θ : ℝ) (D : Occ k) (R : C → Occ k) (t : Finset C) (L : List C) :
    Commute (markedOp θ (regionG J D)) (bundle J θ R t L) := by
  unfold bundle
  induction L with
  | nil => exact Commute.one_right _
  | cons c L ih =>
    rw [chosenProduct]
    split
    · exact (mark_commute θ D (R c)).mul_right ih
    · exact ih

theorem bundle_union (θ : ℝ) (R : C → Occ k) {t u : Finset C} (L : List C)
    (hd : Disjoint t u) :
    bundle J θ R (t ∪ u) L = bundle J θ R t L * bundle J θ R u L := by
  unfold bundle
  induction L with
  | nil => simp [chosenProduct]
  | cons c L ih =>
    by_cases ht : c ∈ t
    · have hu := disjoint_left.mp hd ht
      simp only [chosenProduct,mem_union,ht,hu,true_or,if_true,if_false,ih,Matrix.mul_assoc]
    by_cases hu : c ∈ u
    · have e := (mark_bundle (J:=J) θ (R c) R t L).eq
      unfold bundle at e
      simp only [chosenProduct,mem_union,ht,hu,false_or,if_true,if_false,ih]
      rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
    · simp [chosenProduct,ht,hu,ih]

theorem bundle_travel (θ : ℝ) (R S : C → Occ k) (t : Finset C) (L : List C)
    {A : DoubleOp (Occ k × J)}
    (h : ∀ c ∈ t, travels (regionG J (R c)) (regionG J (S c)) A) :
    bundle J θ R t L * A = A * bundle J θ S t L := by
  unfold bundle
  induction L with
  | nil => simp [chosenProduct]
  | cons c L ih =>
    by_cases hc : c ∈ t
    · have e := travels_mark (h c hc) θ
      unfold travels at e
      simp only [chosenProduct,if_pos hc,Matrix.mul_assoc,ih]
      rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
    · simpa only [chosenProduct,if_neg hc] using ih

theorem bundle_step (θ : ℝ) (R S : C → Occ k) {t u : Finset C} (L : List C)
    (hd : Disjoint t u) {A : DoubleOp (Occ k × J)}
    (h : ∀ c ∈ u, travels (regionG J (R c)) (regionG J (S c)) A) (X : Twin k J) :
    applyTwin (bundle J θ R (t ∪ u) L) (applyTwin A X) =
      applyTwin (bundle J θ R t L) (applyTwin A (applyTwin (bundle J θ S u L) X)) := by
  rw [bundle_union θ R L hd,applyTwin_mul]
  exact congrArg (applyTwin (bundle J θ R t L)) (by
    rw [← applyTwin_mul,bundle_travel θ R S u L h,applyTwin_mul])

end Monitoring.Twist
