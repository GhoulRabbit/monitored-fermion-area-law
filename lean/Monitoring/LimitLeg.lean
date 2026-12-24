import Monitoring.LimitCost

/-! The amplified one-leg bound survives convergence in measure.
A polar factor is needed at just one matrix at a time. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}
variable {K : Ω → Mat k} {B : ℕ → Ω → Mat k} {T : ℝ}

def converges (ξ : Measure Ω) (B : ℕ → Ω → Mat k) (K : Ω → Mat k) : Prop :=
  TendstoInMeasure ξ (fun i ω => rowsOf (B i ω)) atTop (fun ω => rowsOf (K ω))

theorem lift_continuous : Continuous (fun M : RecordRows k => Matrix.of M) :=
  continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)

theorem leg_continuous (a : Mode k) (Y : Auxiliary k)
    (U : Matrix (Mode k) (Mode k) ℂ) :
    Continuous (fun M : RecordRows k => (Sector.readout a (Matrix.of M) Y * Uᴴ).trace.re) := by
  have h : Continuous (fun M : RecordRows k => Sector.readout a (Matrix.of M) Y) := by
    apply continuous_matrix
    intro i j
    simp only [readout_slice]
    exact (((continuous_const.matrix_mul lift_continuous).matrix_mul
      continuous_const).matrix_mul lift_continuous.matrix_conjTranspose).matrix_trace
  exact Complex.continuous_re.comp (h.matrix_mul continuous_const).matrix_trace

theorem converges.leg (h : converges ξ B K) (hk : entrywise K) (ht : 0 ≤ T)
    (ha : ∀ i, amplified ξ (B i) T) : amplified ξ K T := by
  intro a Y
  obtain ⟨r,_,hr⟩ := TendstoInMeasure.exists_seq_tendsto_ae h
  refine pass_cost (f:=fun i ω => schmidtSum (Sector.readout a (B (r i) ω) Y))
    (mul_nonneg ht (schmidt_nonneg Y)) (measurable_leg hk a Y)
    (fun _ => schmidt_nonneg _) (fun i => (ha (r i) a Y).1)
    (fun _ _ => schmidt_nonneg _) (fun i => (ha (r i) a Y).2) ?_
  filter_upwards [hr] with ω hw
  obtain ⟨U,hu,_,hU⟩ := polar_witness (Sector.readout a (K ω) Y)
  refine ⟨fun i => (Sector.readout a (B (r i) ω) Y * Uᴴ).trace.re,?_,
    Eventually.of_forall fun _ => schmidt_dual _ hu⟩
  rw [schmidtSum,← hU]
  exact ((leg_continuous a Y U).tendsto (rowsOf (K ω))).comp hw

theorem converges.normal (h : converges ξ B K)
    (hn : ∀ i, ∀ᵐ ω ∂ξ, rowsOf (B i ω) ∈ closure (admits chainMajorana)) :
    ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana) :=
  in_closure_of_in_measure hn h

end Monitoring.Approximation
