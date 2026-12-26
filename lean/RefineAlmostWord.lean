import RefineAlmostProd

/-! # Independent finite products of almost complete pulses. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ}

theorem almost_map {g : Λ → Ω} (hg : MeasurePreserving g ρ ξ)
    (hk : entrywise K) (hl : entrywise L)
    (h : AlmostPaired ρ (fun u => K (g u)) (fun u => L (g u)) e) :
    AlmostPaired ξ K L e := by
  refine ⟨complete_map hg hk h.left,hl,?_,?_,?_⟩
  · intro i j
    apply (memLp_two_iff_integrable_sq_norm (hl i j).aestronglyMeasurable).mpr
    apply (hg.integrable_comp ((hl i j).norm.pow_const 2).aestronglyMeasurable).mp
    exact (memLp_two_iff_integrable_sq_norm (h.right i j).aestronglyMeasurable).mp (h.sq i j)
  · intro i j
    rw [cross_apply,change_record hg ((hk.adjoint.product hl) i j)]
    exact h.bound i j
  · intro i j
    rw [cross_apply,change_record hg ((hl.adjoint.product hl) i j)]
    exact h.self i j

theorem AlmostPaired.refresh [SFinite ξ] [SFinite η] {f : Ω × Ω → Ω}
    (h : AlmostPaired ξ K L e) (a : AlmostPaired η X Y d)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) (hY : ∀ p, Y (f p) = Y p.2) :
    AlmostPaired μ (fun ω => X ω * K ω) (fun ω => Y ω * L ω)
      (e + (1+e) * (dim k ^ 2 * d)) := by
  apply almost_map hf (a.left.1.product h.left.1) (a.right.product h.right)
  simp only [hK,hL,hX,hY]
  exact h.prod a

theorem exp_step (u v : ℝ) :
    Real.exp u - 1 + (1 + (Real.exp u - 1)) * v ≤ Real.exp (v+u) - 1 := by
  rw [Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_pos u).le]

variable {I : Type*} [Fintype I] {F G : I → Ω → Mat k} {v : I → ℝ}
variable [IsProbabilityMeasure ξ]

theorem almost_word (h : ∀ i, AlmostPaired ξ (F i) (G i) (v i)) {l : List I} (hn : l.Nodup) :
    AlmostPaired (Measure.pi fun _ : I => ξ) (word (coordinate F) l)
      (word (coordinate G) l) (Real.exp (dim k ^ 2 * cost v l) - 1) := by
  induction l with
  | nil =>
    simpa only [word,cost,List.map_nil,List.sum_nil,mul_zero,Real.exp_zero,sub_self] using
      (almost_self (one_complete (k:=k) (Measure.pi fun _ : I => ξ)))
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

    rw [cost,List.map_cons,List.sum_cons,mul_add]
    exact hp.mono (exp_step _ _)


end Monitoring.Refine
