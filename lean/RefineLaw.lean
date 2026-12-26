import RefineCancellation

/-!
# Completeness on rearranging independent records

The first lemma is the heterogeneous-record variant of Bond.complete_prod.
No invertibility of the record maps or of the operators is required.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {V : Λ → Mat k}

theorem complete_prod [SFinite ξ] [SFinite ρ] (hk : Sector.complete ξ K) (hl : Sector.complete ρ V) :
    Sector.complete (ξ.prod ρ) (fun p => V p.2 * K p.1) := by
  refine ⟨(hl.1.precompose measurable_snd).product (hk.1.precompose measurable_fst),?_⟩
  intro i j
  let f := fun (r s : Occ k) ω => star (K ω r i) * K ω s j
  let g := fun (r s : Occ k) ω => ((V ω)ᴴ * V ω) r s
  have h1 (r s : Occ k) : Integrable (f r s) ξ :=
    (toL2_inner (entries_L2 hk r i) (entries_L2 hk s j)).1
  have h2 (r s : Occ k) := (hl.2 r s).1
  have h3 (r s : Occ k) : Integrable (fun p => f r s p.1 * g r s p.2) (ξ.prod ρ) :=
    (h1 r s).mul_prod (h2 r s)
  have h4 (r : Occ k) : Integrable (fun p => ∑ s, f r s p.1 * g r s p.2) (ξ.prod ρ) :=
    integrable_finset_sum _ fun s _ => h3 r s
  have he (p : Ω × Λ) : ((V p.2 * K p.1)ᴴ * (V p.2 * K p.1)) i j =
      ∑ r, ∑ s, f r s p.1 * g r s p.2 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V p.2)ᴴ,Matrix.mul_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [conjTranspose_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold f g
    ring
  simp_rw [he]
  refine ⟨integrable_finset_sum _ fun r _ => h4 r,?_⟩
  rw [integral_finset_sum _ (fun r _ => h4 r),← (hk.2 i j).2]
  simp only [Matrix.mul_apply,conjTranspose_apply]
  rw [integral_finset_sum _ (fun r _ => h1 r r)]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ (fun s _ => h3 r s)]
  have hi (s : Occ k) : (∫ p, f r s p.1 * g r s p.2 ∂ξ.prod ρ) =
      (∫ ω, f r s ω ∂ξ) * (1 : Mat k) r s := by
    rw [integral_prod_mul (f r s) (g r s)]
    exact congrArg ((∫ ω, f r s ω ∂ξ) * ·) (hl.2 r s).2
  simp_rw [hi]
  simp [one_apply,f]


theorem complete_map {f : Λ → Ω} (hf : MeasurePreserving f ρ ξ)
    (hk : entrywise K) (hv : Sector.complete ρ (fun p => K (f p))) :
    Sector.complete ξ K := by
  refine ⟨hk,fun i j => ?_⟩
  have hm := (hk.adjoint.product hk) i j
  refine ⟨(hf.integrable_comp hm.aestronglyMeasurable).mp (hv.2 i j).1,?_⟩
  rw [change_record hf hm]
  exact (hv.2 i j).2

variable {H : Ω → Mat k} {α β : Measure Ω} {g f : Ω × Ω → Ω}

set_option maxHeartbeats 620000 in
theorem complete_insert [SFinite α] [SFinite β] [SFinite ξ] [SFinite η]
    (ha : Sector.complete α H) (hb : Sector.complete β L) (hx : Sector.complete η X)
    (hg : MeasurePreserving g (α.prod β) ξ)
    (gH : ∀ p, H (g p) = H p.1) (gL : ∀ p, L (g p) = L p.2)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hL : ∀ p, L (f p) = L p.1) (hH : ∀ p, H (f p) = H p.1)
    (hX : ∀ p, X (f p) = X p.2) :
    Sector.complete μ (fun ω => H ω * (X ω * L ω)) := by
  let v := fun p : (Ω × Ω) × Ω => f (g (p.2,p.1.1),p.1.2)
  have hv : MeasurePreserving v ((β.prod η).prod α) μ := by
    have hc := (measurePreserving_prodAssoc α β η).symm MeasurableEquiv.prodAssoc
    exact hf.comp ((hg.prod (MeasurePreserving.id η)).comp
      (hc.comp Measure.measurePreserving_swap))
  apply complete_map hv (ha.1.product (hx.1.product hb.1))
  simp only [v,hH,hX,hL,gH,gL]
  change Sector.complete ((β.prod η).prod α) (fun p => H p.2 * (X p.1.2 * L p.1.1))
  exact complete_prod (K:=fun p : Ω × Ω => X p.2 * L p.1) (V:=H)
    (ξ:=β.prod η) (ρ:=α) (Bond.complete_prod hb hx) ha

theorem complete_split [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (ha : Sector.complete α H) (hb : Sector.complete β L)
    (hg : MeasurePreserving g (α.prod β) ξ)
    (gH : ∀ p, H (g p) = H p.1) (gL : ∀ p, L (g p) = L p.2) :
    Sector.complete ξ L ∧ Sector.complete ξ (fun ω => H ω * L ω) := by
  have hv : MeasurePreserving (fun p : Ω × Ω => g p.swap) (β.prod α) ξ :=
    hg.comp Measure.measurePreserving_swap
  refine ⟨?_,Bond.complete_refresh hv (fun p => gL p.swap) (fun p => gH p.swap) hb ha⟩
  simpa only [one_mul] using Bond.complete_refresh hv (fun p => gL p.swap) (fun _ => rfl)
    hb (one_complete α)

end Monitoring.Refine
