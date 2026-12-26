import RefineSimMix
import RefineSimPulse

/-! # The simultaneous affine Gram matrix under independent inputs. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {a b t : ℝ} [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]

omit [IsProbabilityMeasure ξ] in
theorem conj_int {f : Ω → ℂ} (hf : Integrable f ξ) :
    Integrable (fun x => star (f x)) ξ := by
  apply hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_star (f x)).le

omit [IsProbabilityMeasure ξ] in
theorem integral_star {f : Ω → ℂ} : (∫ x, star (f x) ∂ξ) = star (∫ x, f x ∂ξ) :=
  integral_conj

theorem cross_center_prod (h : FirstOrder ξ K L t a) (g : FirstOrder η X Y t b)
    (i j : Occ k) :
    Integrable (fun p => ((L p.1 - (1:Mat k))ᴴ * (Y p.2 - (1:Mat k))) i j) (ξ.prod η) ∧
    ‖cross (ξ.prod η) (fun p => L p.1 - 1) (fun p => Y p.2 - 1) i j‖ ≤ dim k * (a*t * (b*t)) := by
  have ho (r : Occ k) : Integrable (fun p => star ((L p.1 - (1:Mat k)) r i) *
      ((Y p.2 - (1:Mat k)) r j)) (ξ.prod η) :=
    (conj_int ((h.center r i).integrable (by norm_num))).mul_prod
      ((g.center r j).integrable (by norm_num))
  simp only [cross_apply,Matrix.mul_apply,conjTranspose_apply]
  refine ⟨integrable_finset_sum _ fun r _ => ho r,?_⟩
  rw [integral_finset_sum _ (fun r _ => ho r)]
  calc
    _ ≤ ∑ _ : Occ k, a*t * (b*t) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [integral_prod_mul (fun ω => star ((L ω - 1) r i)) (fun ω => (Y ω - 1) r j),
        integral_star,norm_mul,norm_star]
      exact mul_le_mul (h.inc r i).mean (g.inc r j).mean (norm_nonneg _) (h.inc r i).nonneg
    _ = _ := by simp [dim]

theorem self_sum (h : FirstOrder ξ K L t a) (g : FirstOrder η X Y t b)
    (i j : Occ k) :
    ‖cross (ξ.prod η) (fun p => Y p.2 + (L p.1 - (1:Mat k))) (fun p => Y p.2 + (L p.1 - (1:Mat k))) i j -
      (1:Mat k) i j‖ ≤ (a+b + dim k*(2*a*b))*t^2 := by
  let f := fun p : Ω × Ω => Y p.2 + (L p.1 - (1:Mat k))
  have he (p : Ω × Ω) : ((f p)ᴴ * f p) i j - (1:Mat k) i j =
      (((L p.1)ᴴ * L p.1) i j - (1:Mat k) i j) +
      (((Y p.2)ᴴ * Y p.2) i j - (1:Mat k) i j) +
      ((L p.1 - (1:Mat k))ᴴ * (Y p.2 - (1:Mat k))) i j +
      star (((L p.1 - (1:Mat k))ᴴ * (Y p.2 - (1:Mat k))) j i) := by
    rw [← conjTranspose_apply]
    simp only [f,conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,mul_add,add_mul,mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.add_apply,Matrix.sub_apply]
    ring
  have hu := (cross_entries h.pair.sq h.pair.sq i j).1
  have hv := (cross_entries g.pair.sq g.pair.sq i j).1
  have h1 := ((fst_law ξ η).integrable_comp hu.aestronglyMeasurable).mpr hu
  have h2 := ((snd_law ξ η).integrable_comp hv.aestronglyMeasurable).mpr hv
  simp only [Function.comp_def] at h1 h2
  have h3 := (cross_center_prod h g i j).1
  have h4 := conj_int (cross_center_prod h g j i).1
  have h0 := integrable_const (μ:=ξ.prod η) ((1:Mat k) i j)
  have hx := h1.sub h0
  have hy := h2.sub h0
  have hw := ((hx.add hy).add h3).add h4
  have hz : (∫ p, ((f p)ᴴ * f p) i j ∂ξ.prod η) - (1:Mat k) i j =
      (cross ξ L L i j - (1:Mat k) i j) + (cross η Y Y i j - (1:Mat k) i j) +
      cross (ξ.prod η) (fun p => L p.1 - 1) (fun p => Y p.2 - 1) i j +
      star (cross (ξ.prod η) (fun p => L p.1 - 1) (fun p => Y p.2 - 1) j i) := by
    have hz : Integrable (fun p => ((f p)ᴴ * f p) i j) (ξ.prod η) := by
      apply (hw.add h0).congr
      exact Eventually.of_forall fun p => (eq_add_of_sub_eq (he p)).symm
    have he' := integral_congr_ae (μ:=ξ.prod η) (Eventually.of_forall he)
    rw [integral_sub hz h0] at he'
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at he'
    rw [he']
    refine (integral_add ((hx.add hy).add h3) h4).trans ?_
    rw [integral_add' (hx.add hy) h3,integral_add' hx hy,
      integral_sub' h1 h0,integral_sub' h2 h0,integral_star]
    rw [integral_fun_fst (fun ω => ((L ω)ᴴ * L ω) i j),
      integral_fun_snd (fun ω => ((Y ω)ᴴ * Y ω) i j)]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,cross_apply]
  change ‖(∫ p, ((f p)ᴴ * f p) i j ∂ξ.prod η) - (1:Mat k) i j‖ ≤ _
  rw [hz]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_star]
  linarith only [norm_add_le (cross ξ L L i j - (1:Mat k) i j)
      (cross η Y Y i j - (1:Mat k) i j),h.pair.self i j,g.pair.self i j,
      (cross_center_prod h g i j).2,(cross_center_prod h g j i).2]




omit [IsProbabilityMeasure ξ] in
theorem Small.pull {u : Ω → ℂ} (h : Small ξ u e) {Λ : Type*} [MeasurableSpace Λ]
    {ρ : Measure Λ} {g : Λ → Ω} (hg : MeasurePreserving g ρ ξ) :
    Small ρ (fun x => u (g x)) e := by
  have hm := h.meas.comp hg.measurable
  have hs : MemLp (fun x => u (g x)) 2 ρ := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    exact (hg.integrable_comp (h.meas.norm.pow_const 2).aestronglyMeasurable).mpr
      ((memLp_two_iff_integrable_sq_norm h.meas.aestronglyMeasurable).mp h.sq)
  refine ⟨hm,hs,?_,?_⟩
  · have hv := h.norm
    rw [lp_norm_sq] at hv
    rw [← hg.map_eq,integral_map] at hv
    · rw [lp_norm_sq]; exact hv
    · exact hg.measurable.aemeasurable
    · rw [hg.map_eq]; exact (h.meas.norm.pow_const 2).aestronglyMeasurable
  rw [← change_record hg h.meas]
  exact h.mean

omit [IsProbabilityMeasure ξ] in
theorem FirstOrder.pull (h : FirstOrder ξ K L t a) {Λ : Type*} [MeasurableSpace Λ]
    {ρ : Measure Λ} {g : Λ → Ω} (hg : MeasurePreserving g ρ ξ) :
    FirstOrder ρ (fun x => K (g x)) (fun x => L (g x)) t a :=
  ⟨h.pos,h.pair.pull hg,h.near.pull hg,fun i j => (h.inc i j).pull hg⟩

set_option maxHeartbeats 500000 in
theorem FirstOrder.combine (h : FirstOrder ξ K L t a) (g : FirstOrder ξ X Y t b)
    (ht : 0 ≤ t) {f : Ω × Ω → Ω} (hf : MeasurePreserving f (ξ.prod ξ) ξ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) (hY : ∀ p, Y (f p) = Y p.2) :
    FirstOrder ξ (fun ω => X ω * K ω) (fun ω => Y ω + (L ω - 1)) t (fuse k a b) := by
  have ha := h.pos
  have hb := g.pos
  have hdim : 0 ≤ dim k := by unfold dim; positivity
  have hp : 0 ≤ fuse k a b := by unfold fuse; positivity
  have hi (i j : Occ k) : Small ξ
      (fun ω => (Y ω + (L ω - 1)) i j - (1:Mat k) i j) (fuse k a b*t) := by
    have he (ω : Ω) : (Y ω + (L ω - 1)) i j - (1:Mat k) i j =
        (L ω i j - (1:Mat k) i j) + (Y ω i j - (1:Mat k) i j) := by
      simp only [Matrix.add_apply,Matrix.sub_apply]; ring
    simp_rw [he]
    apply ((h.inc i j).plus (g.inc i j)).mono
    rw [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    unfold fuse
    linarith only [ha,hb,mul_nonneg (sq_nonneg (dim k)) hb,
      show 0 ≤ dim k ^ 2 * (3*a*b) by positivity,show 0 ≤ dim k * (2*a*b) by positivity]
  have hn := h.near.refresh g.near hf (fun _ => rfl) hK (fun _ => rfl) hX
  simp only [Matrix.one_mul] at hn
  have hm : entrywise (fun ω => Y ω + (L ω - 1)) :=
    fun i j => (g.pair.right i j).add (h.center_meas i j)
  have hs : square ξ (fun ω => Y ω + (L ω - 1)) := by
    intro i j
    exact (g.pair.sq i j).add (h.center i j)
  refine ⟨hp,⟨hn.right,hm,hs,?_,?_⟩,hn.mono ?_,hi⟩
  · intro i j
    rw [cross_apply,change_record hf ((hn.right.1.adjoint.product hm) i j)]
    simp only [hX,hK,hY,hL]
    apply (mixed_limit h g i j).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold fuse
    linarith only [ha,hb,show 0 ≤ dim k * (2*a*b) by positivity]
  · intro i j
    rw [cross_apply,change_record hf ((hm.adjoint.product hm) i j)]
    simp only [hY,hL]
    apply (self_sum h g i j).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold fuse
    linarith only [ha,hb,mul_nonneg (sq_nonneg (dim k)) hb,
      show 0 ≤ dim k ^ 2 * (3*a*b) by positivity]
  rw [← mul_assoc (dim k ^ 2),← add_mul]
  apply mul_le_mul_of_nonneg_right _ ht
  unfold fuse
  linarith only [ha,hb,show 0 ≤ dim k * (2*a*b) by positivity,
    show 0 ≤ dim k ^ 2 * (3*a*b) by positivity]


open scoped Classical
variable {I : Type} [Fintype I] {F G : I → Ω → Mat k} {v : I → ℝ}

def instant (G : I → Ω → Mat k) : List I → Ω → Mat k
  | [] => fun _ => 1
  | i::l => fun x => G i x + (instant G l x - 1)

omit [MeasurableSpace Ω] [Fintype I] in
theorem instant_congr (H : I → Ω → Mat k) {x y : Ω} {l : List I}
    (h : ∀ i ∈ l, H i x = H i y) : instant H l x = instant H l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [instant]
    rw [h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [MeasurableSpace Ω] [Fintype I] in
theorem instant_sum (H : I → Ω → Mat k) (x : Ω) {l : List I} (hn : l.Nodup) :
    instant H l x = 1 + ∑ i ∈ l.toFinset, (H i x - 1) := by
  induction l with
  | nil => simp [instant]
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hn
    simp only [instant]
    rw [ih hl,List.toFinset_cons,sum_insert (by simpa using hne)]
    abel

theorem simultaneous_product (h : ∀ i, FirstOrder ξ (F i) (G i) t (v i))
    (ht : 0 ≤ t) {l : List I} (hn : l.Nodup) :
    FirstOrder (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (instant (coordinate G) l) t (chainCost k v l) := by
  induction l with
  | nil =>
    simp only [word,instant,chainCost,zero_mul]
    have hu := one_complete (k:=k) (Measure.pi fun _ : I => ξ)
    refine ⟨le_rfl,by simpa using almost_self hu,by simpa using paired_self hu,?_⟩
    intro i j
    simpa using (paired_self hu).small i j
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨f,hf,hf',hf''⟩ := joint_coordinates ξ [i]
    have he (A : I → Ω → Mat k) (p : (I → Ω) × (I → Ω)) :
        ∀ j ∈ l, coordinate A j (f p) = coordinate A j p.1 := by
      intro j hj
      exact congrArg (A j) (hf'' j (by simpa using (show j ≠ i from fun he => hne (he ▸ hj))) p)
    have hu (A : I → Ω → Mat k) (p : (I → Ω) × (I → Ω)) :
        coordinate A i (f p) = coordinate A i p.2 :=
      congrArg (A i) (hf' i (by simp) p)
    exact (ih hl).combine ((h i).pull (eval_law ξ i)) ht hf
      (fun p => word_congr (he F p)) (fun p => instant_congr _ (he G p)) (hu F) (hu G)


end Monitoring.Refine
