import Monitoring.SelectionNormal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Passage from matrix products converging in mean square to recordwise frames. -/
noncomputable section
namespace Monitoring.Frame
open MeasureTheory Set Filter Topology Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

theorem in_closure_of_in_measure {Z : Type*} [MetricSpace Z] {S : Set Z}
    {F : ℕ → Ω → Z} {f : Ω → Z}
    (hF : ∀ n, ∀ᵐ ω ∂ξ, F n ω ∈ closure S)
    (hc : TendstoInMeasure ξ F atTop f) :
    ∀ᵐ ω ∂ξ, f ω ∈ closure S := by
  obtain ⟨n,_,hn⟩ := hc.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hF,hn] with ω hw h
  exact isClosed_closure.mem_of_tendsto h (Eventually.of_forall fun i => hw (n i))

variable {k : ℕ}
abbrev RecordRows (k : ℕ) := Rows (Occ k) ℂ

theorem majorana_of_ms {F : ℕ → Ω → RecordRows k} {K : Ω → Operator (Occ k)}
    (hk : entrywise K) (hf : ∀ n, AEStronglyMeasurable (F n) ξ)
    (had : ∀ n, ∀ᵐ ω ∂ξ, F n ω ∈ closure (admits chainMajorana))
    (hc : Tendsto (fun n => eLpNorm (F n - (fun ω => rowsOf (K ω))) 2 ξ) atTop (𝓝 0)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) := by
  have hm : Measurable (fun ω => rowsOf (K ω)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hk i)
  apply measurable_majorana_form hk
  exact in_closure_of_in_measure had
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hf hm.aestronglyMeasurable hc)

end Monitoring.Frame
