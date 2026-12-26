import BondPass
import TwistChain

/-! The real two-copy cost survives convergence in measure of the
physical matrix alone. The normal frames need not converge. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector MeasureTheory Filter Topology Twist
open scoped symmDiff

variable {k : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {ξ : Measure Ω} {B : ℕ → Ω → Mat k} {K : Ω → Mat k}
    {θ T : ℝ} {l : List (Fin k)}

omit [Fintype J] [DecidableEq J] in
theorem boost_continuous {E : Type*} [TopologicalSpace E] {X : E → Twin k J}
    (h : Continuous X) (θ : ℝ) (l : List (Fin k)) :
    Continuous (fun x => boost θ l (X x)) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    apply continuous_matrix
    intro a b
    simp only [boost,boostSite,of_apply]
    split
    · simp only [hyperbolicGate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        pairFlip,of_apply]
      exact (continuous_const.mul (ih.matrix_elem _ _)).add
        (continuous_const.mul (continuous_const.mul (ih.matrix_elem _ _)))
    exact ih.matrix_elem _ _

omit [Fintype J] [DecidableEq J] in
theorem double_continuous (θ : ℝ) (l : List (Fin k)) (X Y : Matrix (Occ k) J ℂ) :
    Continuous (fun M : RecordRows k =>
      boost θ l (Twist.join (Matrix.of M * X) (Matrix.of M * Y))) := by
  apply boost_continuous
  apply continuous_matrix
  intro i j
  exact ((output_continuous X).matrix_elem i.1 i.2).mul
    ((output_continuous Y).matrix_elem j.1 j.2)

theorem converges.real_cost (h : converges ξ B K) (hk : entrywise K)
    (hb : ∀ n, entrywise (B n)) (ht : 0 ≤ T)
    (hr : ∀ n, realCost ξ (B n) J l θ T) : realCost ξ K J l θ T := by
  intro X Y hx hy
  let G := fun M : RecordRows k => boost θ l (Twist.join (Matrix.of M * X) (Matrix.of M * Y))
  have hc : Continuous G := double_continuous θ l X Y
  have hm {K' : Ω → Mat k} (he : entrywise K') :
      entrywise (fun ω => G (rowsOf (K' ω))) := fun i j =>
    (hc.matrix_elem i j).measurable.comp (row_measurable he)
  obtain ⟨r,_,ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae h
  have hs : ∀ n, recordPrice ξ (fun ω => G (rowsOf (B (r n) ω))) T :=
    fun n => ⟨hm (hb _),hr (r n) X Y hx hy⟩
  refine (Bond.price_limit ht hs (hm hk) ?_).2
  filter_upwards [ha] with ω hw
  intro i j
  exact (hc.matrix_elem i j).continuousAt.tendsto.comp hw

end Monitoring.Approximation