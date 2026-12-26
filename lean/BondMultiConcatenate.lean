import BondMultiEulerProduct

/-! L² convergence under the product record law.  The conclusion identifies
the limiting matrix with the ordered product of the two limiting instruments. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}
open Bond ProbabilityTheory

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ}
    {V : Λ → Mat k} {A B : ℕ → Ω → Mat k} {C D : ℕ → Λ → Mat k}

theorem Matched.prod [SFinite ξ] [SFinite ρ] (h : Matched ξ A B) (a : Matched ρ C D) :
    Matched (ξ.prod ρ) (fun n p => C n p.2 * A n p.1) (fun n p => D n p.2 * B n p.1) := by
  obtain ⟨E,he,hp⟩ := h
  obtain ⟨F,hd,hq⟩ := a
  exact ⟨fun n => E n + (1+E n)*(dim k ^ 2 * F n),
    by simpa using he.add ((he.const_add 1).mul (hd.const_mul (dim k ^ 2))),
    fun n => (hp n).prod (hq n)⟩

theorem Matched.complete (h : Matched ξ A B) (n : ℕ) : Sector.complete ξ (A n) := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp n).left

theorem cross_limit (hk : Sector.complete ξ K) (ha : ∀ n, Sector.complete ξ (A n))
    (hs : strong ξ A K) (i j : Occ k) :
    Tendsto (fun n => ‖cross ξ K (A n) i j - (1 : Mat k) i j‖) atTop (𝓝 0) := by
  have hx (l : Occ k) := toL2_limit (fun n => entries_L2 (ha n) l j)
    (entries_L2 hk l j) (hs.coordinate l j)
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  rw [← cross_self hk, (cross_entries (entries_L2 hk) (entries_L2 hk) i j).2]
  simp_rw [fun n => (cross_entries (entries_L2 hk) (entries_L2 (ha n)) i j).2]
  exact tendsto_finset_sum univ fun l _ => tendsto_const_nhds.inner (hx l)

theorem matched_limit (hk : Sector.complete ξ K) (ha : ∀ n, Sector.complete ξ (A n))
    (hs : strong ξ A K) : Matched ξ (fun _ => K) A := by
  let r := fun n (i j : Occ k) => ‖cross ξ K (A n) i j - (1 : Mat k) i j‖
  have hr (n : ℕ) (i j : Occ k) : 0 ≤ r n i j := norm_nonneg _
  refine ⟨fun n => ∑ i, ∑ j, r n i j,?_,fun n =>
    ⟨hk,(ha n).1,entries_L2 (ha n),fun i j => ?_,fun i j => ?_⟩⟩
  · simpa [r] using tendsto_finset_sum univ fun i _ =>
      tendsto_finset_sum univ fun j _ => cross_limit hk ha hs i j
  · exact (single_le_sum (f:=r n i) (fun j _ => hr n i j) (mem_univ j)).trans
      (single_le_sum (f:=fun i => ∑ j, r n i j)
        (fun i _ => sum_nonneg fun j _ => hr n i j) (mem_univ i))
  rw [cross_self (ha n),sub_self,norm_zero]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => hr n i j

theorem strong_product [SFinite ξ] [SFinite ρ]
    (hk : Sector.complete ξ K) (hv : Sector.complete ρ V)
    (ha : ∀ n, Sector.complete ξ (A n)) (hc : ∀ n, Sector.complete ρ (C n))
    (hs : strong ξ A K) (ht : strong ρ C V) :
    strong (ξ.prod ρ) (fun n p => C n p.2 * A n p.1) (fun p => V p.2 * K p.1) := by
  apply ((matched_limit hk ha hs).prod (matched_limit hv hc ht)).strong (complete_prod hk hv).1
  simp [strong]

end Monitoring.Refine
