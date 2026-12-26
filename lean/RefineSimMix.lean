import RefineSimBase

/-! # Centered mixed moments for simultaneous updates. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {a b t : ℝ} [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]

omit [IsProbabilityMeasure ξ] in
theorem cross_add_sq (hk : square ξ K) (hl : square ξ L) (hx : square ξ X) (i j : Occ k) :
    cross ξ K (fun ω => L ω + X ω) i j = cross ξ K L i j + cross ξ K X i j := by
  simp only [cross_apply,mul_add,Matrix.add_apply]
  exact integral_add (cross_entries hk hl i j).1 (cross_entries hk hx i j).1

theorem FirstOrder.mix (h : FirstOrder ξ K L t a) (r s i j : Occ k) :
    ‖weight ξ K (fun ω => L ω - 1) r s i j‖ ≤ 3 * (a*t) :=
  h.near.mix_small (h.inc s j) r i

omit [IsProbabilityMeasure ξ] in
theorem FirstOrder.center (h : FirstOrder ξ K L t a) : square ξ (fun ω => L ω - 1) :=
  fun i j => (h.inc i j).sq

omit [IsProbabilityMeasure ξ] in
theorem FirstOrder.center_meas (h : FirstOrder ξ K L t a) : entrywise (fun ω => L ω - 1) :=
  fun i j => (h.inc i j).meas

theorem mixed_pair (h : FirstOrder ξ K L t a) (g : FirstOrder η X Y t b)
    (i j : Occ k) :
    cross (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 + (L p.1 - 1)) i j -
    cross ξ K L i j =
      (∑ r, ∑ s, weight ξ K (fun _ => 1) r s i j *
        (cross η X Y r s - (1:Mat k) r s)) +
      (∑ r, ∑ s, weight ξ K (fun ω => L ω - 1) r s i j *
        (cross η X (fun _ => 1) r s - (1:Mat k) r s)) := by
  have hu := one_complete (k:=k) ξ
  have hv := one_complete (k:=k) η
  have hk := entries_L2 h.pair.left
  have hx := entries_L2 g.pair.left
  have he := cross_add_sq (square_two hk hx h.pair.left.1 g.pair.left.1)
    (square_two (entries_L2 hu) g.pair.sq hu.1 g.pair.right)
    (square_two h.center (entries_L2 hv) h.center_meas hv.1) i j
  rw [cross_two_sq hk (entries_L2 hu) hx g.pair.sq,
    cross_two_sq hk h.center hx (entries_L2 hv)] at he
  simp only [Matrix.mul_one,Matrix.one_mul] at he
  have hf := cross_add_sq hk (entries_L2 hu) h.center i j
  rw [cross_identity_sq hk (entries_L2 hu),cross_identity_sq hk h.center] at hf
  simp only [add_sub_cancel] at hf
  simp only [mul_sub,sum_sub_distrib]
  rw [he,hf]
  ring

theorem mixed_limit (h : FirstOrder ξ K L t a) (g : FirstOrder η X Y t b)
    (i j : Occ k) :
    ‖cross (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 + (L p.1 - 1)) i j -
      (1:Mat k) i j‖ ≤ (a + dim k^2*b + dim k^2*(3*a*b))*t^2 := by
  rw [← sub_add_sub_cancel _ (cross ξ K L i j),mixed_pair h g]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (h.pair.bound i j)).trans ?_)
  calc
    _ ≤ (∑ _ : Occ k, ∑ _ : Occ k, b*t^2) +
        (∑ _ : Occ k, ∑ _ : Occ k, (3*(a*t))*(b*t)) + a*t^2 := by
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (cross_weight_le_one h.pair.left (one_complete ξ) r s i j)).trans (g.pair.bound r s)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
        rw [norm_mul,reverse_gram]
        exact mul_le_mul (h.mix r s i j) (g.near.bound s r) (norm_nonneg _)
          ((norm_nonneg _).trans (h.mix r s i j))
    _ = _ := by simp [dim]; ring


end Monitoring.Refine
