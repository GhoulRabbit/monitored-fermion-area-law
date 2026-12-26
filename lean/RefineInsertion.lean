import RefineIndependent

/-!
# Insertion of a shared pulse at different positions

The path on the left inserts X at the end. On the right, the same
pulse and the same increment are inserted immediately before a block H.
The mixed moment factors without assuming that H commutes with X.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


variable {H : Ω → Mat k} {f : Ω × Ω → Ω}

def block (ξ : Measure Ω) (K H L : Ω → Mat k) (s a b t i j : Occ k) :=
  ∫ ω, star (K ω s i) * (H ω a b * L ω t j) ∂ξ

theorem cross_block (hk : Sector.complete ξ K)
    (hh : ∀ a b t j, MemLp (fun ω => H ω a b * L ω t j) 2 ξ) (i j : Occ k) :
    cross ξ K (fun ω => H ω * L ω) i j =
      ∑ s, ∑ a, ∑ b, ∑ t, block ξ K H L s a b t i j *
        (star ((1 : Mat k) a s) * (1 : Mat k) b t) := by
  have hi (s t : Occ k) := (toL2_inner (entries_L2 hk s i) (hh s t t j)).1
  simp only [cross_apply,Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]
  rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun t _ => hi s t)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun t _ => hi s t)]
  simp [Matrix.one_apply,block]

set_option maxHeartbeats 950000 in
theorem cross_insert [SFinite ξ] [SFinite η]
    (hk : Sector.complete ξ K) (hx : Sector.complete η X) (hm : entrywise H) (hl : entrywise L)
    (hh : ∀ a b t j, MemLp (fun ω => H ω a b * L ω t j) 2 ξ)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hH : ∀ p, H (f p) = H p.1) (hX : ∀ p, X (f p) = X p.2) (i j : Occ k) :
    cross μ (fun ω => X ω * K ω) (fun ω => H ω * (X ω * L ω)) i j =
      ∑ s, ∑ a, ∑ b, ∑ t, block ξ K H L s a b t i j * weight η X X a b s t := by
  let u := fun (s a b t : Occ k) ω => star (K ω s i) * (H ω a b * L ω t j)
  let v := fun (s a b t : Occ k) ω => star (X ω a s) * X ω b t
  let g := fun s a b t (p : Ω × Ω) => u s a b t p.1 * v s a b t p.2
  have h1 (s a b t : Occ k) : Integrable (g s a b t) (ξ.prod η) :=
    (toL2_inner (entries_L2 hk s i) (hh a b t j)).1.mul_prod
      (toL2_inner (entries_L2 hx a s) (entries_L2 hx b t)).1
  have h2 (s a b : Occ k) :
      Integrable (fun p => ∑ t, g s a b t p) (ξ.prod η) :=
    integrable_finset_sum _ (fun t _ => h1 s a b t)
  have h3 (s a : Occ k) :
      Integrable (fun p => ∑ b, ∑ t, g s a b t p) (ξ.prod η) :=
    integrable_finset_sum _ (fun b _ => h2 s a b)
  have h4 (s : Occ k) :
      Integrable (fun p => ∑ a, ∑ b, ∑ t, g s a b t p) (ξ.prod η) :=
    integrable_finset_sum _ (fun a _ => h3 s a)
  have he (p : Ω × Ω) :
      ((X p.2 * K p.1)ᴴ * (H p.1 * (X p.2 * L p.1))) i j =
      ∑ s, ∑ a, ∑ b, ∑ t, g s a b t p := by
    rw [conjTranspose_mul,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => sum_congr rfl fun t _ => ?_
    unfold g u v
    ring
  have hme := (hx.1.product hk.1).adjoint.product (hm.product (hx.1.product hl))
  rw [cross_apply,change_record hf (hme i j)]
  simp only [hK,hL,hX,hH,he]
  rw [integral_finset_sum _ (fun s _ => h4 s)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun a _ => h3 s a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ (fun b _ => h2 s a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finset_sum _ (fun t _ => h1 s a b t)]
  exact sum_congr rfl fun t _ => integral_prod_mul (u s a b t) (v s a b t)

end Monitoring.Refine
