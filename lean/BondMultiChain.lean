import RowDistance
import Cut

/-! Summing the clock-independent spatial discount on an arbitrarily cut chain.
The physical positions can be any permutation of the occupation order. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Frontier
open scoped Classical
variable {I : Type*} {m n B : ℕ} {ends : I → Occ (m+n)}
    {f : Fin (m+n) → Fin (m+n)} {q : ℝ}

theorem price_at_vertex (hf : Function.Injective f) (v : Fin (m+n))
    (hq : 0 ≤ q) (hu : q < 1) :
    (∑ i : Fin m, q^(Nat.dist (f (i.castAdd n)).val (f v).val + 1)) ≤ 2*(q/(1-q)) := by
  let d := fun i : Fin m => Nat.dist (f (i.castAdd n)).val (f v).val
  let p := fun i : Fin m => (f (i.castAdd n)).val ≤ (f v).val
  have side (s : Finset (Fin m)) (hi : Set.InjOn d s) :
      (∑ i ∈ s, q^(d i+1)) ≤ q/(1-q) := by
    have hs : s.image d ⊆ range (m+n) := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      apply mem_range.mpr
      unfold d Nat.dist
      omega
    rw [← sum_image hi (f:=fun r => q^(r+1))]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg hq _)).trans
      (geometric_cap _ hq hu)
  rw [← sum_filter_add_sum_filter_not univ p,two_mul]
  apply add_le_add (side _ ?_) (side _ ?_)
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    unfold p at hi' hj'
    simp only [d,Nat.dist_eq_sub_of_le hi',Nat.dist_eq_sub_of_le hj'] at he
    have he' := hf (show f (i.castAdd n) = f (j.castAdd n) from Fin.ext (by omega))
    exact Fin.ext (congrArg (@Fin.val (m+n)) he')
  intro i hi j hj he
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  unfold p at hi' hj'
  simp only [d,Nat.dist_eq_sub_of_le_right (le_of_not_ge hi'),
    Nat.dist_eq_sub_of_le_right (le_of_not_ge hj')] at he
  have he' := hf (show f (i.castAdd n) = f (j.castAdd n) from Fin.ext (by omega))
  exact Fin.ext (congrArg (@Fin.val (m+n)) he')

variable [Fintype I]

theorem anchor {v w : Fin (m+n)} {t : ℕ}
    (hn : Nearest ends (fun i => (f i).val)) (hp : Path ends v w t)
    (hv : paint m n v = false) (hw : paint m n w = true) :
    ∃ e ∈ boundaryEdges ends (paint m n), ∃ y ∈ ends e,
      Nat.dist (f w).val (f y).val + 1 ≤ t := by
  induction hp with
  | nil => simp [hw] at hv
  | @step u r _ e hu w hw' ih =>
    by_cases h : paint m n u = true
    · obtain ⟨b,hb,y,hy,hd⟩ := ih h
      refine ⟨b,hb,y,hy,?_⟩
      have h1 := hn e u hu w hw'
      have h2 := hn e w hw' u hu
      dsimp only at h1 h2
      unfold Nat.dist at *
      omega
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,u,hu,w,hw',by rw [hw]; exact h⟩,
      w,hw',by simp⟩

theorem chain_discount (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hf : Function.Injective f) (hn : Nearest ends (fun i => (f i).val))
    (hq : 0 ≤ q) (hu : q < 1) :
    (∑ i ∈ range m, q^depth m n ends B i) ≤
    (m:ℝ)*q^B + (boundaryEdges ends (paint m n)).card * (4*(q/(1-q))) := by
  let S := boundaryEdges ends (paint m n)
  let r := fun (i : Fin m) (v : Fin (m+n)) => q^(Nat.dist (f (i.castAdd n)).val (f v).val + 1)
  have hr (i v) : 0 ≤ r i v := pow_nonneg hq _
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i : Fin m, (q^B + ∑ e ∈ S, ∑ v ∈ ends e, r i v) := by
      refine sum_le_sum fun i _ => ?_
      rw [depth_at]
      rcases distance_spec (ends:=ends) (B:=B) (i.castAdd n) with hc|⟨j,hj⟩
      · rw [hc]
        exact le_add_of_nonneg_right (sum_nonneg fun e _ => sum_nonneg fun v _ => hr i v)
      have hv : paint m n (j.natAdd m) = false := by simp [paint]
      have hw : paint m n (i.castAdd n) = true := by simp [paint]
      obtain ⟨e,he,y,hy,hd⟩ := anchor hn hj hv hw
      refine le_add_of_nonneg_of_le (pow_nonneg hq _) ?_
      exact (pow_le_pow_of_le_one hq hu.le hd).trans
        ((single_le_sum (f:=r i) (fun v _ => hr i v) hy).trans
          (single_le_sum (f:=fun e => ∑ v ∈ ends e, r i v)
            (fun _ _ => sum_nonneg fun v _ => hr i v) he))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
      refine add_le_add le_rfl ?_
      change _ ≤ (S.card:ℝ) * _
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun e _ => ?_
      rw [sum_comm]
      refine (sum_le_sum (fun v (_ : v ∈ ends e) => price_at_vertex hf v hq hu)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have hc : ((ends e).card:ℝ) ≤ 2 := by exact_mod_cast h2 e
      have hp : 0 ≤ q/(1-q) := div_nonneg hq (sub_nonneg.mpr hu.le)
      linarith only [mul_le_mul_of_nonneg_right hc hp]

end Monitoring.Bond.Row
