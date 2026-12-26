import RefineTriangle

/-! # Varying coefficients on the shared fine atoms -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open scoped Classical
variable {I : Type*} [Fintype I] {F G : I → Ω → Mat k} {b v : I → ℝ}

theorem joint_coordinates (ξ : Measure Ω) [IsProbabilityMeasure ξ] (l : List I) :
    ∃ f : (I → Ω) × (I → Ω) → (I → Ω),
      MeasurePreserving f ((Measure.pi fun _ => ξ).prod (Measure.pi fun _ => ξ))
        (Measure.pi fun _ => ξ) ∧
      (∀ i ∈ l, ∀ p, f p i = p.2 i) ∧ (∀ i ∉ l, ∀ p, f p i = p.1 i) := by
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
    exact congrArg (fun z => z.1 ⟨i,hi⟩) (h p)
  · intro i hi p
    exact congrArg (fun z => z.2 ⟨i,hi⟩) (h p)


variable [IsProbabilityMeasure ξ]

theorem paired_word (h : ∀ i, Paired ξ (F i) (G i) (v i)) {l : List I} (hn : l.Nodup) :
    Paired (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (word (coordinate G) l) (dim k ^ 2 * cost v l) := by
  induction l with
  | nil =>
    simpa only [word,cost,List.map_nil,List.sum_nil,mul_zero] using
      (paired_self (one_complete (k:=k) (Measure.pi fun _ : I => ξ)))
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨f,hf,hf',hf''⟩ := joint_coordinates ξ [i]
    have he (A : I → Ω → Mat k) (p : (I → Ω) × (I → Ω)) :
        word (coordinate A) l (f p) = word (coordinate A) l p.1 := by
      apply word_congr
      intro j hj
      exact congrArg (A j) (hf'' j (by simpa using (show j ≠ i from fun he => hne (he ▸ hj))) p)
    have hu (A : I → Ω → Mat k) (p : (I → Ω) × (I → Ω)) :
        coordinate A i (f p) = coordinate A i p.2 :=
      congrArg (A i) (hf' i (by simp) p)
    have hp := (ih hl).refresh ((h i).pull (eval_law ξ i)) hf (he F) (he G) (hu F) (hu G)
    rw [cost,List.map_cons,List.sum_cons,mul_add,add_comm]
    exact hp

theorem paired_cell (h : ∀ i, Near ξ (F i) (b i)) (hb : ∀ i, 0 ≤ b i)
    (hv : ∀ i, Paired ξ (F i) (G i) (v i)) {l r : List I} (hn : l.Nodup) (hp : l.Perm r) :
    Paired (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (word (coordinate G) r) (2 * (shuffleCost k (cost b l) + dim k ^ 2 * cost v l)) := by
  have ha := (permutation_product h hb hn hp).trans (paired_word hv (hp.nodup_iff.mp hn))
  unfold cost at *
  rw [(hp.map v).sum_eq]
  exact ha

def cellRate (k : ℕ) (C : ℝ) := 12 * dim k ^ 6 * C ^ 2

theorem paired_rate (h : ∀ i, Near ξ (F i) (b i)) (hb : ∀ i, 0 ≤ b i)
    (hv : ∀ i, Paired ξ (F i) (G i) (v i)) {l r : List I} (hn : l.Nodup) (hp : l.Perm r)
    {C w : ℝ} (hc : cost b l ≤ C*w) (hr : 2 * dim k ^ 2 * cost v l ≤ d) :
    Paired (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (word (coordinate G) r) (cellRate k C*w^2+d) := by
  apply (paired_cell h hb hv hn hp).mono
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cost_nonneg hb l) hc 2)
    (by positivity : 0 ≤ 12 * dim k ^ 6)
  unfold shuffleCost cellRate
  linarith only [hi,hr]

end Monitoring.Refine
