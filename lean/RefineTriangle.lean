import RefineCoordinates

/-!
# Joining two coupled comparisons

The intermediate operator is complete. The extra polarization term
is bounded by the two squared column errors, preserving second order.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


set_option maxHeartbeats 510000 in
theorem Paired.trans (h : Paired ξ K L e) (a : Paired ξ L Y d) :
    Paired ξ K Y (2 * (e+d)) := by
  refine ⟨h.left,a.right,fun i j => ?_⟩
  let u := fun r => (entries_L2 h.left r i).toLp _ - (entries_L2 h.right r i).toLp _
  let v := fun r => (entries_L2 a.left r j).toLp _ - (entries_L2 a.right r j).toLp _
  have hi : cross ξ K Y i j - (1 : Mat k) i j =
      ((cross ξ K L i j - (1 : Mat k) i j) + (cross ξ L Y i j - (1 : Mat k) i j)) -
        ∑ r, ⟪u r, v r⟫_ℂ := by
    have ha := (cross_entries (entries_L2 h.right) (entries_L2 a.left) i j).2
    rw [cross_self h.right] at ha
    rw [(cross_entries (entries_L2 h.left) (entries_L2 a.right) i j).2,
      (cross_entries (entries_L2 h.left) (entries_L2 h.right) i j).2,
      (cross_entries (entries_L2 a.left) (entries_L2 a.right) i j).2,ha]
    simp only [u,v,inner_sub_left,inner_sub_right,sum_sub_distrib]
    ring
  have hj : ‖∑ r, ⟪u r, v r⟫_ℂ‖ ≤ e+d := by
    calc
      _ ≤ ∑ r, (‖u r‖ ^ 2 + ‖v r‖ ^ 2)/2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
        apply (norm_inner_le_norm _ _).trans
        nlinarith only [sq_nonneg (‖u r‖ - ‖v r‖)]
      _ ≤ e+d := by
        rw [← sum_div,sum_add_distrib]
        have hu : ∑ r, ‖u r‖ ^ 2 ≤ 2*e := h.column i
        have hv : ∑ r, ‖v r‖ ^ 2 ≤ 2*d := a.column j
        linarith only [hu,hv]
  rw [hi,two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h.bound i j) (a.bound i j))) hj)

theorem Paired.replace_ae (h : Paired ξ K L e)
    (hx : entrywise X) (hy : entrywise Y) (hX : K =ᵐ[ξ] X) (hY : L =ᵐ[ξ] Y) :
    Paired ξ X Y e := by
  have hb (A B : Ω → Mat k) (hA : Sector.complete ξ A)
      (hB : entrywise B) (hAB : A =ᵐ[ξ] B) : Sector.complete ξ B := by
    refine ⟨hB,fun i j => ?_⟩
    have hi : (fun ω => ((A ω)ᴴ * A ω) i j) =ᵐ[ξ] (fun ω => ((B ω)ᴴ * B ω) i j) := by
      filter_upwards [hAB] with ω hω
      rw [hω]
    exact ⟨(hA.2 i j).1.congr hi,(integral_congr_ae hi).symm.trans (hA.2 i j).2⟩
  refine ⟨hb K X h.left hx hX,hb L Y h.right hy hY,fun i j => ?_⟩
  have hi : cross ξ X Y i j = cross ξ K L i j := by
    refine integral_congr_ae ?_
    filter_upwards [hX,hY] with ω h₁ h₂
    rw [h₁,h₂]
  rw [hi]
  exact h.bound i j

end Monitoring.Refine
