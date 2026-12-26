import RefineLaw

/-!
# One insertion in a reordering of independent pulses

The new pulse has linear mean cost d. A second linear factor comes
from deleting the identity part of the entire intervening block.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


variable [IsProbabilityMeasure ξ] {H : Ω → Mat k} {g f : Ω × Ω → Ω} {t : ℝ}

def shuffleCost (k : ℕ) (t : ℝ) := 6 * dim k ^ 6 * t ^ 2

theorem Paired.insert
    (h : Paired ξ K (fun ω => H ω * L ω) (shuffleCost k t))
    (hk : Near ξ K (dim k ^ 2 * t)) (hh : Near ξ H (dim k ^ 2 * t))
    (hl : Sector.complete ξ L) (hx : Near ξ X d)
    (hg : MeasurePreserving g (ξ.prod ξ) ξ)
    (gH : ∀ p, H (g p) = H p.1) (gL : ∀ p, L (g p) = L p.2)
    (hf : MeasurePreserving f (ξ.prod ξ) ξ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hH : ∀ p, H (f p) = H p.1) (hX : ∀ p, X (f p) = X p.2) :
    Paired ξ (fun ω => X ω * K ω) (fun ω => H ω * (X ω * L ω))
      (shuffleCost k (d+t)) := by
  have hb := complete_insert hh.right hl hx.right hg gH gL hf hL hH hX
  have h0 (a b r j : Occ k) :
      Small ξ (fun ω => (H ω - 1) a b * L ω r j) (dim k ^ 2 * t) := by
    exact (hh.small a b).mul_entry hl hg (fun p => by rw [gH]) gL r j
  refine ⟨Bond.complete_refresh hf hK hX h.left hx.right,hb,fun i j => ?_⟩
  have hb' := exchange hk hx hh.right.1 hl h.right hb h0 hf hK hL hH hX i j
  rw [← sub_add_sub_cancel _ (cross ξ K (fun ω => H ω * L ω) i j)]
  apply ((norm_add_le _ _).trans (add_le_add hb' (h.bound i j))).trans
  unfold shuffleCost
  have hp : 0 ≤ 6 * dim k ^ 6 * d ^ 2 := by positivity
  linarith only [hp]


end Monitoring.Refine
