import RefinePermutation
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Actual independent records from a finite product law -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open scoped Classical
variable {I Λ : Type*} [Fintype I] [MeasurableSpace Λ] {ρ : Measure Λ}

theorem complete_pull {g : Λ → Ω} (h : Sector.complete ξ K) (hg : MeasurePreserving g ρ ξ) :
    Sector.complete ρ (fun u => K (g u)) := by
  refine ⟨h.1.precompose hg.measurable,fun i j => ?_⟩
  have hm := (h.1.adjoint.product h.1) i j
  refine ⟨(hg.integrable_comp hm.aestronglyMeasurable).mpr (h.2 i j).1,?_⟩
  exact (change_record hg hm).symm.trans (h.2 i j).2

theorem Paired.pull {g : Λ → Ω} (h : Paired ξ K L e) (hg : MeasurePreserving g ρ ξ) :
    Paired ρ (fun u => K (g u)) (fun u => L (g u)) e := by
  refine ⟨complete_pull h.left hg,complete_pull h.right hg,fun i j => ?_⟩
  have hm := (h.left.1.adjoint.product h.right.1) i j
  rw [cross_apply,← change_record hg hm]
  exact h.bound i j

variable [IsProbabilityMeasure ξ] [IsProbabilityMeasure ρ]

def coordinate (F : I → Ω → Mat k) (i : I) (p : I → Ω) := F i (p i)

theorem eval_law (ξ : Measure Ω) [IsProbabilityMeasure ξ] (i : I) :
    MeasurePreserving (fun p : I → Ω => p i) (Measure.pi fun _ => ξ) ξ := by
  refine ⟨measurable_pi_apply _,Measure.ext fun s hs => ?_⟩
  have he : (fun p : I → Ω => p i) ⁻¹' s =
      Set.pi Set.univ (fun j => if j = i then s else Set.univ) := by
    ext p
    constructor
    · intro h j _
      by_cases hji : j = i
      · subst j
        simpa using (show p i ∈ s from h)
      · simp [hji]
    · intro h
      simpa using h i (Set.mem_univ i)
  rw [Measure.map_apply (measurable_pi_apply _) hs,he,Measure.pi_pi]
  simp [apply_ite ξ]

theorem fst_law (ξ : Measure Ω) (ρ : Measure Λ) [IsProbabilityMeasure ρ] :
    MeasurePreserving Prod.fst (ξ.prod ρ) ξ :=
  ⟨measurable_fst, Measure.fst_prod⟩

theorem snd_law (ξ : Measure Ω) (ρ : Measure Λ) [IsProbabilityMeasure ξ] [SFinite ρ] :
    MeasurePreserving Prod.snd (ξ.prod ρ) ρ :=
  ⟨measurable_snd, Measure.snd_prod⟩

theorem independent_coordinates (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (F : I → Ω → Mat k) : independent (Measure.pi fun _ : I => ξ) (coordinate F) := by
  intro l
  let P := fun i : I => i ∈ l
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Ω) P
  let f := fun p : (I → Ω) × (I → Ω) => E.symm ((E p.2).1,(E p.1).2)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ => ξ) P
  have h (p : (I → Ω) × (I → Ω)) : E (f p) = ((E p.2).1,(E p.1).2) :=
    E.apply_symm_apply _
  refine ⟨f,?_,?_,?_⟩
  · exact (he.symm E).comp ((((fst_law _ _).comp he).prod
      ((snd_law _ _).comp he)).comp Measure.measurePreserving_swap)
  · intro i hi p
    exact congrArg (F i) (congrArg (fun z => z.1 ⟨i,hi⟩) (h p))
  · intro i hi p
    exact congrArg (F i) (congrArg (fun z => z.2 ⟨i,hi⟩) (h p))

theorem permutation_product {F : I → Ω → Mat k} {b : I → ℝ}
    (h : ∀ i, Near ξ (F i) (b i)) (hb : ∀ i, 0 ≤ b i)
    {l r : List I} (hn : l.Nodup) (hp : l.Perm r) :
    Paired (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (word (coordinate F) r) (shuffleCost k (cost b l)) :=
  permutation (independent_coordinates ξ F) (fun i => (h i).pull (eval_law ξ i)) hb hn hp

end Monitoring.Refine
