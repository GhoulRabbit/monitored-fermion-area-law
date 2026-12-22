import Monitoring.SchmidtTriangle
import Monitoring.Records
import Mathlib.Topology.Instances.Matrix

/-! Measurability of the trace norm from its polar representation. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory Finset
variable {D J Ω : Type*} [Fintype D] [Fintype J] [DecidableEq D] [MeasurableSpace Ω]

def entrywise (M : Ω → Matrix D J ℂ) : Prop := ∀ i j, Measurable (fun ω => M ω i j)

theorem measurable_schmidt_fun :
    Measurable (fun f : D → J → ℂ => schmidtSum (Matrix.of f)) := by
  apply measurable_of_Ioi
  intro t
  have e : (fun f : D → J → ℂ => schmidtSum (Matrix.of f)) ⁻¹' Set.Ioi t =
      ⋃ U : {U : Matrix D J ℂ // leftContraction U},
        {f : D → J → ℂ | t < ((Matrix.of f) * U.valᴴ).trace.re} := by
    ext f
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨V,hV,_,hv⟩ := polar_witness (Matrix.of f)
      exact ⟨⟨V,hV⟩,by simpa only [hv] using h⟩
    · rintro ⟨V,h⟩
      exact h.trans_le (schmidt_dual _ V.property)
  rw [e]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro U
  apply isOpen_lt continuous_const
  apply Complex.continuous_re.comp
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).mul continuous_const

theorem measurable_schmidt {M : Ω → Matrix D J ℂ} (hm : entrywise M) :
    Measurable (fun ω => schmidtSum (M ω)) := by
  have h : Measurable (fun ω i j => M ω i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hm i)
  exact measurable_schmidt_fun.comp h

end Monitoring
