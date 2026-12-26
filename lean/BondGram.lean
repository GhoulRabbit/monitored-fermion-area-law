import BondSingleLayer

/-! Completeness under composition on independent records. The two
Gram integrals are factored before the final finite cancellation. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame Clip Sector MeasureTheory Approximation
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    [SFinite ξ] [SFinite η] {K L : Ω → Mat k}

theorem complete_prod (hk : Sector.complete ξ K) (hl : Sector.complete η L) :
    Sector.complete (ξ.prod η) (fun p => L p.2 * K p.1) := by
  refine ⟨(hl.1.precompose measurable_snd).product (hk.1.precompose measurable_fst),?_⟩
  intro i j
  let f := fun (r s : Occ k) ω => star (K ω r i) * K ω s j
  let g := fun (r s : Occ k) ω => ((L ω)ᴴ * L ω) r s
  have h1 (r s : Occ k) : Integrable (f r s) ξ :=
    (toL2_inner (entries_L2 hk r i) (entries_L2 hk s j)).1
  have h2 (r s : Occ k) := (hl.2 r s).1
  have h3 (r s : Occ k) : Integrable (fun p => f r s p.1 * g r s p.2) (ξ.prod η) :=
    (h1 r s).mul_prod (h2 r s)
  have h4 (r : Occ k) : Integrable (fun p => ∑ s, f r s p.1 * g r s p.2) (ξ.prod η) :=
    integrable_finset_sum _ fun s _ => h3 r s
  have he (p : Ω × Ω) : ((L p.2 * K p.1)ᴴ * (L p.2 * K p.1)) i j =
      ∑ r, ∑ s, f r s p.1 * g r s p.2 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (L p.2)ᴴ,Matrix.mul_apply]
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
  have hi (s : Occ k) : (∫ p, f r s p.1 * g r s p.2 ∂ξ.prod η) =
      (∫ ω, f r s ω ∂ξ) * (1 : Mat k) r s := by
    rw [integral_prod_mul (f r s) (g r s)]
    exact congrArg ((∫ ω, f r s ω ∂ξ) * ·) (hl.2 r s).2
  simp_rw [hi]
  simp [one_apply,f]

theorem complete_refresh {f : Ω × Ω → Ω} (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.2)
    (hk : Sector.complete ξ K) (hl : Sector.complete η L) :
    Sector.complete μ (fun ω => L ω * K ω) := by
  have he := hl.1.product hk.1
  refine ⟨he,?_⟩
  intro i j
  have hm := ((he.adjoint.product he) i j).aestronglyMeasurable (μ:=μ)
  have h := (complete_prod hk hl).2 i j
  refine ⟨(hf.integrable_comp hm).mp ?_,?_⟩
  · simpa only [Function.comp_def,hK,hL] using h.1
  rw [← hf.map_eq,MeasureTheory.integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hm)]
  simpa only [hK,hL] using h.2

end Monitoring.Bond
