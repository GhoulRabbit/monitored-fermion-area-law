import BondPass
import BondSplit

/-! The block estimate in the continuum needs only the physical Boolean
switches. Complex parameters and holomorphy are confined to finite
products of the original matrix exponentials. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Approximation
open scoped Kronecker
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ]
    {k : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    {l : List I} {R h ν τ : ℝ}
    {K : (I → ℂ) → Ω → Mat k} {B : ℕ → (I → ℂ) → Ω → Mat k}

def Approx (ξ : Measure Ω) (l : List I) (K : (I → ℂ) → Ω → Mat k)
    (h ν τ : ℝ) : Prop :=
  ∃ B : ℕ → (I → ℂ) → Ω → Mat k,
    (∀ n, budget ξ l (B n) h ν τ) ∧
    (∀ s ⊆ l.toFinset, converges ξ (fun n => B n (activate s)) (K (activate s)))

omit [SFinite ξ] in
theorem of_local_grid (hb : ∀ n, budget ξ l (B n) h ν τ)
    (hk : ∀ s ⊆ l.toFinset, entrywise (K (activate s)))
    (hg : ∀ s ⊆ l.toFinset, grid ξ (fun n => B n (activate s)) (K (activate s))) :
    Approx ξ l K h ν τ := by
  refine ⟨B,hb,fun s hs => (hg s hs).strong.in_measure ?_ (hk s hs)⟩
  exact fun n => ((hb n).total (le_refl 0)).entries _

omit [SFinite ξ] [Fintype J] in
theorem boolean_entries (hl : l.Nodup)
    (hk : ∀ s ⊆ l.toFinset, entrywise (K (activate s))) :
    entrywise (mixed l (bondPair J K) 0) := by
  intro i j
  simp_rw [mixed_zero hl]
  simp only [coefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    bondPair,pairOp,onFirst,kronecker_apply]
  refine Finset.measurable_sum _ fun s hs => ?_
  have hm := hk s (mem_powerset.mp hs)
  exact measurable_const.mul (((hm _ _).mul measurable_const).mul
    ((hm _ _).mul measurable_const))

theorem Approx.price (p : Approx ξ l K h ν τ) (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ s ⊆ l.toFinset, entrywise (K (activate s))) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (mixed l (bondPair J K) 0 ω) X)
      (Monitoring.price R h ν τ ^ l.length * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := twin_limit hc hl X
  refine price_limit ?_ (fun n => (hb (r n)).price hr hl X)
    ((boolean_entries hl hk).twin (constant_entries X)) ht
  exact mul_nonneg (pow_nonneg
    (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hr.le)) _) (schmidt_nonneg _)

omit [SFinite ξ] [MeasurableSpace Ω] in
theorem boolean_commute {P : DoubleOp (Occ k × J)} {ω : Ω} (hl : l.Nodup)
    (hk : ∀ s ⊆ l.toFinset, Commute P (bondPair J K (activate s) ω)) :
    Commute P (mixed l (bondPair J K) 0 ω) := by
  rw [mixed_zero hl,coefficient]
  apply Commute.sum_right
  exact fun s hs => (hk s (mem_powerset.mp hs)).smul_right _

end Monitoring.Bond