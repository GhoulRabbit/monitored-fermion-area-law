import RefineOverlap
import BondGram

/-!
# Transport of local mixed Gram defects

No independence is needed between the coupled coarse and fine records of one cell.
The record of that pair is refreshed jointly, independently of earlier cells.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


def weight (ξ : Measure Ω) (K L : Ω → Mat k) (r s i j : Occ k) :=
  ∫ ω, star (K ω r i) * L ω s j ∂ξ

theorem cross_identity (h : Paired ξ K L e) (i j : Occ k) :
    cross ξ K L i j = ∑ r, ∑ s, weight ξ K L r s i j * (1 : Mat k) r s := by
  have hp (r : Occ k) (_ : r ∈ univ) :=
    (toL2_inner (entries_L2 h.left r i) (entries_L2 h.right r j)).1
  simp only [cross_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [integral_finset_sum univ hp]
  simp [Matrix.one_apply,weight]

variable [SFinite ξ] [SFinite η]

theorem cross_prod (h : Paired ξ K L e) (a : Paired η X Y d) (i j : Occ k) :
    cross (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 * L p.1) i j =
      ∑ r, ∑ s, weight ξ K L r s i j * cross η X Y r s := by
  let f := fun (r s : Occ k) ω => star (K ω r i) * L ω s j
  let g := fun (r s : Occ k) ω => ((X ω)ᴴ * Y ω) r s
  have h1 (r s : Occ k) : Integrable (f r s) ξ :=
    (toL2_inner (entries_L2 h.left r i) (entries_L2 h.right s j)).1
  have h2 (r s : Occ k) : Integrable (g r s) η :=
    (cross_entries (entries_L2 a.left) (entries_L2 a.right) r s).1
  have h3 (r s : Occ k) : Integrable (fun p => f r s p.1 * g r s p.2) (ξ.prod η) :=
    (h1 r s).mul_prod (h2 r s)
  have h4 (r : Occ k) : Integrable (fun p => ∑ s, f r s p.1 * g r s p.2) (ξ.prod η) :=
    integrable_finset_sum _ fun s _ => h3 r s
  have he (p : Ω × Ω) : ((X p.2 * K p.1)ᴴ * (Y p.2 * L p.1)) i j =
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

variable {f : Ω × Ω → Ω}

theorem cross_refresh (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) (hY : ∀ p, Y (f p) = Y p.2)
    (h : Paired ξ K L e) (a : Paired η X Y d) (i j : Occ k) :
    cross μ (fun ω => X ω * K ω) (fun ω => Y ω * L ω) i j =
      ∑ r, ∑ s, weight ξ K L r s i j * cross η X Y r s := by
  have he := a.left.1.product h.left.1
  have he' := a.right.1.product h.right.1
  have hm := ((he.adjoint.product he') i j).aestronglyMeasurable (μ:=μ)
  rw [cross_apply,← hf.map_eq,MeasureTheory.integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hm)]
  simp only [hK,hL,hX,hY]
  exact cross_prod h a i j

abbrev dim (k : ℕ) : ℝ := Fintype.card (Occ k)

theorem Paired.refresh (h : Paired ξ K L e) (a : Paired η X Y d)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) (hY : ∀ p, Y (f p) = Y p.2) :
    Paired μ (fun ω => X ω * K ω) (fun ω => Y ω * L ω) (e + dim k ^ 2 * d) := by
  refine ⟨Bond.complete_refresh hf hK hX h.left a.left,
    Bond.complete_refresh hf hL hY h.right a.right, fun i j => ?_⟩
  rw [← sub_add_sub_cancel _ (cross ξ K L i j), add_comm e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.bound i j))
  rw [cross_refresh hf hK hL hX hY h a, cross_identity h, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Occ k, ∑ _ : Occ k, d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (cross_weight_le_one h.left h.right r s i j)).trans (a.bound r s)
    _ = dim k ^ 2 * d := by simp [dim,sq,mul_assoc]

theorem Paired.refresh_same (h : Paired ξ K L e) (a : Sector.complete η X)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) :
    Paired μ (fun ω => X ω * K ω) (fun ω => X ω * L ω) e := by
  simpa only [mul_zero, add_zero] using h.refresh (paired_self a) hf hK hL hX hX

end Monitoring.Refine
