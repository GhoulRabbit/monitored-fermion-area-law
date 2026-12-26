import RefineInsertion

/-! # Cancellation of the constant contribution in an insertion -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


variable {H : Ω → Mat k} {f : Ω × Ω → Ω}

theorem paired_exists (hk : Sector.complete ξ K) (hl : Sector.complete ξ L) :
    ∃ c : ℝ, Paired ξ K L c := by
  let v := fun i j => ‖cross ξ K L i j - (1 : Mat k) i j‖
  refine ⟨∑ i, ∑ j, v i j,hk,hl,fun i j => ?_⟩
  exact (single_le_sum (f:=v i) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ b, v a b)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))

theorem cross_common [SFinite ξ] [SFinite η]
    (hk : Sector.complete ξ K) (hl : Sector.complete ξ L) (hx : Sector.complete η X)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) (i j : Occ k) :
    cross μ (fun ω => X ω * K ω) (fun ω => X ω * L ω) i j = cross ξ K L i j := by
  obtain ⟨c,h⟩ := paired_exists hk hl
  rw [cross_refresh hf hK hL hX hX h (paired_self hx),cross_self hx,cross_identity h]

theorem cross_center (hk : Sector.complete ξ K) (hl : Sector.complete ξ L)
    (ha : Sector.complete ξ (fun ω => H ω * L ω)) (i j : Occ k) :
    cross ξ K (fun ω => H ω * L ω) i j - cross ξ K L i j =
      cross ξ K (fun ω => (H ω - 1) * L ω) i j := by
  rw [cross_apply,cross_apply,cross_apply,← integral_sub
    (cross_entries (entries_L2 hk) (entries_L2 ha) i j).1
    (cross_entries (entries_L2 hk) (entries_L2 hl) i j).1]
  simp only [Matrix.sub_mul,one_mul,Matrix.mul_sub,Matrix.sub_apply]

set_option maxHeartbeats 950000 in
theorem exchange [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (hk : Near ξ K e) (hx : Near η X d) (hm : entrywise H) (hl : Sector.complete ξ L)
    (ha : Sector.complete ξ (fun ω => H ω * L ω))
    (hb : Sector.complete μ (fun ω => H ω * (X ω * L ω)))
    (hh : ∀ a b t j, Small ξ (fun ω => (H ω - 1) a b * L ω t j) e)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hH : ∀ p, H (f p) = H p.1) (hX : ∀ p, X (f p) = X p.2) (i j : Occ k) :
    ‖cross μ (fun ω => X ω * K ω) (fun ω => H ω * (X ω * L ω)) i j -
      cross ξ K (fun ω => H ω * L ω) i j‖ ≤ dim k ^ 4 * (3*e * (4*d)) := by
  have hc := cross_common hk.right hl hx.right hf hK hL hX i j
  have ha' := Bond.complete_refresh hf hK hX hk.right hx.right
  have hb' := Bond.complete_refresh hf hL hX hl hx.right
  have hm' : entrywise (fun ω => H ω - 1) := fun a b => (hm a b).sub measurable_const
  have hH' (p : Ω × Ω) : H (f p) - 1 = H p.1 - 1 := by rw [hH]
  rw [← sub_sub_sub_cancel_right _ _ (cross ξ K L i j)]
  conv_lhs => arg 1; arg 1; arg 2; rw [← hc]
  rw [cross_center ha' hb' hb,cross_center hk.right hl ha,
    cross_insert hk.right hx.right hm' hl.1 (fun a b t j => (hh a b t j).sq)
      hf hK hL hH' hX, cross_block hk.right (fun a b t j => (hh a b t j).sq)]
  calc
    _ ≤ ∑ _ : Occ k, ∑ _ : Occ k, ∑ _ : Occ k, ∑ _ : Occ k, 3*e * (4*d) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (hk.mix_small (hh a b t j) s i) (hx.moment a s b t)
        (norm_nonneg _) ((norm_nonneg _).trans (hk.mix_small (hh a b t j) s i))
    _ = _ := by simp [dim]; ring

end Monitoring.Refine
