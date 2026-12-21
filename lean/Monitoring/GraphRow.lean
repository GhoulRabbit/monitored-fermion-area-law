import Monitoring.Expansion
import Monitoring.Shell

open Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J R C H E : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  [Fintype H] [Inhabited H] [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CStarRing R] [NormOneClass R]
  [DecidableEq E] {ξ P : Measure Ω} {A : Finset ℕ} {cut : Finset E}
  {z q T d x : ℝ} {i : ℕ} {p : Ω → ℝ} {W : J → R} {f : Ω → J → ℝ}

/-- Closed components have the same underlying labels in the two
    explorations. An initial component pays q^visits at most T.
    For a closed component the restarted price includes the spatial
    weight whose inverse is d. -/
def Rebased (F : Expansion C H ξ p W f z q)
    (D : Anchors C H E A cut q x) (i : ℕ) (d T : ℝ) : Prop :=
  ∀ c ∈ F.pieces, q ^ F.visits c ≤ T ∨
    (c ∈ D.all ∧ D.source c = i ∧
      historyMass (F.path c) F.price * (z ^ F.bonds c * q ^ F.visits c) ≤ d * D.weight c)

theorem graph_row {δ : ℝ} (F : Expansion C H ξ p W f z q)
    (D : Anchors C H E A cut q x)
    (hW : Clifford W) (h : Discounts z q) (law : RowLaw ξ P p f δ)
    (hd : 0 ≤ d) (ht : 0 ≤ T) (label : Rebased F D i d T) :
    (∫ ω, radius (f ω) ∂P) ≤ d * D.bill i + T := by
  classical
  let s := D.all.filter (fun c => D.source c = i)
  let b := fun c => if c ∈ s then D.weight c else 0
  let w := fun c => historyMass (F.path c) F.price
  have pos (c : C) : 0 ≤ w c := F.bound.path (F.path c)
  have incl : (F.pieces.filter fun c => c ∈ s) ⊆ s := fun _ hc => (mem_filter.mp hc).2
  have paid : ∑ c ∈ F.pieces, b c ≤ D.bill i := by
    unfold b
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg incl (fun c hc _ => D.pos c (mem_filter.mp hc).1)
  apply (F.row hW law).trans
  apply split_price hd ht (history_bound F.bound F.steps F.pieces F.path F.done F.limit) paid
  intro c hc
  have pb : 0 ≤ b c := by
    unfold b
    split
    · next h => exact D.pos c (mem_filter.mp h).1
    · exact le_rfl
  apply (F.estimate c hc).trans
  rcases label c hc with ht' | ⟨hs, hi, pay⟩
  · have disc : z ^ F.bonds c * q ^ F.visits c ≤ T := by
      apply le_trans _ ht'
      simpa only [pow_zero, one_mul] using
        h.mono (Nat.zero_le (F.bonds c)) (le_refl (F.visits c))
    apply le_add_of_nonneg_of_le (mul_nonneg hd pb)
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left disc (pos c)
  · have hc' : c ∈ s := mem_filter.mpr ⟨hs, hi⟩
    exact le_add_of_le_of_nonneg (by simpa only [b, if_pos hc'] using pay)
      (mul_nonneg ht (pos c))

end Monitoring
