import RefineAlmost

/-! # Multiplication of almost complete records and transport between sample spaces. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ : Measure Ω}
    {K L : Ω → Mat k} {e d : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {η : Measure Λ} {X Y : Λ → Mat k}
    


theorem AlmostPaired.pull {g : Λ → Ω} (h : AlmostPaired ξ K L e)
    (hg : MeasurePreserving g η ξ) :
    AlmostPaired η (fun u => K (g u)) (fun u => L (g u)) e := by
  refine ⟨complete_pull h.left hg,h.right.precompose hg.measurable,?_,?_,?_⟩
  · intro i j
    apply (memLp_two_iff_integrable_sq_norm
      ((h.right i j).comp hg.measurable).aestronglyMeasurable).mpr
    exact (hg.integrable_comp ((h.right i j).norm.pow_const 2).aestronglyMeasurable).mpr
      ((memLp_two_iff_integrable_sq_norm (h.right i j).aestronglyMeasurable).mp (h.sq i j))
  · intro i j
    have hm := (h.left.1.adjoint.product h.right) i j
    rw [cross_apply,← change_record hg hm]
    exact h.bound i j
  · intro i j
    have hm := (h.right.adjoint.product h.right) i j
    rw [cross_apply,← change_record hg hm]
    exact h.self i j

theorem diag_limit (hk : square ξ K)
    (hb : ∀ i j, ‖cross ξ K K i j - (1:Mat k) i j‖ ≤ e) (r i : Occ k) :
    ‖(hk r i).toLp _‖ ^ 2 ≤ 1 + e := by
  have hq := (Complex.abs_re_le_norm _).trans (hb i i)
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries hk hk i i).2, Complex.re_sum] at hq
  have hre (v : Lp ℂ 2 ξ) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  simp only [hre] at hq
  exact (single_le_sum (f:=fun s => ‖(hk s i).toLp _‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ r)).trans (by linarith only [(abs_le.mp hq).2])

theorem weight_limit (hk : square ξ K) (hl : square ξ L)
    (hb : ∀ i j, ‖cross ξ K K i j - (1:Mat k) i j‖ ≤ e)
    (hc : ∀ i j, ‖cross ξ L L i j - (1:Mat k) i j‖ ≤ e) (r s i j : Occ k) :
    ‖weight ξ K L r s i j‖ ≤ 1+e := by
  rw [weight,(toL2_inner (hk r i) (hl s j)).2]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith only [diag_limit hk hb r i,diag_limit hl hc s j,
    sq_nonneg (‖(hk r i).toLp _‖-‖(hl s j).toLp _‖)]

theorem cross_identity_sq (hk : square ξ K) (hl : square ξ L) (i j : Occ k) :
    cross ξ K L i j = ∑ r, ∑ s, weight ξ K L r s i j * (1 : Mat k) r s := by
  have hp (r : Occ k) (_ : r ∈ univ) :=
    (toL2_inner (hk r i) (hl r j)).1
  simp only [cross_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [integral_finset_sum univ hp]
  simp [Matrix.one_apply,weight]


variable [SFinite ξ] [SFinite η]

theorem cross_two_sq (hk : square ξ K) (hl : square ξ L) (hx : square η X) (hy : square η Y) (i j : Occ k) :
    cross (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 * L p.1) i j =
      ∑ r, ∑ s, weight ξ K L r s i j * cross η X Y r s := by
  let f := fun (r s : Occ k) ω => star (K ω r i) * L ω s j
  let g := fun (r s : Occ k) ω => ((X ω)ᴴ * Y ω) r s
  have h1 (r s : Occ k) : Integrable (f r s) ξ :=
    (toL2_inner (hk r i) (hl s j)).1
  have h2 (r s : Occ k) : Integrable (g r s) η :=
    (cross_entries (hx) (hy) r s).1
  have h3 (r s : Occ k) : Integrable (fun p => f r s p.1 * g r s p.2) (ξ.prod η) :=
    (h1 r s).mul_prod (h2 r s)
  have h4 (r : Occ k) : Integrable (fun p => ∑ s, f r s p.1 * g r s p.2) (ξ.prod η) :=
    integrable_finset_sum _ fun s _ => h3 r s
  have he (p : Ω × Λ) : ((X p.2 * K p.1)ᴴ * (Y p.2 * L p.1)) i j =
      ∑ r, ∑ s, f r s p.1 * g r s p.2 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (X p.2)ᴴ,Matrix.mul_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [conjTranspose_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold f g
    ring
  simp_rw [cross_apply,he]
  rw [integral_finset_sum _ (fun r _ => h4 r)]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ (fun s _ => h3 r s)]
  exact sum_congr rfl fun s _ => integral_prod_mul (f r s) (g r s)



omit [SFinite ξ] [SFinite η] in
theorem square_two (hk : square ξ K) (hx : square η X) (hm : entrywise K) (hn : entrywise X) :
    square (ξ.prod η) (fun p => X p.2 * K p.1) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply memLp_finset_sum
  intro a _
  have ht := ((hn i a).comp (measurable_snd (α:=Ω))).mul ((hm a j).comp measurable_fst)
  apply (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mpr
  have hs := ((memLp_two_iff_integrable_sq_norm (hm a j).aestronglyMeasurable).mp (hk a j)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (hn i a).aestronglyMeasurable).mp (hx i a))
  simp only [norm_mul,mul_pow,Function.comp_apply]
  simpa only [mul_comm] using hs


end Monitoring.Refine
