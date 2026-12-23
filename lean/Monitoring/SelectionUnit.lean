import Monitoring.SelectionCompact
import Monitoring.HistoryMoment
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact parameter domains for changes of orthonormal basis. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Metric Finset Set

variable {D 𝕜 : Type*} [Fintype D] [DecidableEq D] [RCLike 𝕜]

abbrev Rows (D 𝕜 : Type*) := D → D → 𝕜

def unitSet (D 𝕜 : Type*) [Fintype D] [DecidableEq D] [RCLike 𝕜] :
    Set (Rows D 𝕜) := {U | Matrix.of U * (Matrix.of U)ᴴ = 1}

theorem unit_entry {U : Rows D 𝕜} (h : U ∈ unitSet D 𝕜) (i j : D) : ‖U i j‖ ≤ 1 := by
  have h1 : ∑ t, U i t * star (U i t) = (1 : 𝕜) := by
    have a := congrArg (fun M : Matrix D D 𝕜 => M i i) (show Matrix.of U * (Matrix.of U)ᴴ = 1 from h)
    simpa only [mul_apply,conjTranspose_apply,of_apply,one_apply_eq] using a
  have h2 : ∑ t, ‖U i t‖^2 = (1 : ℝ) := by
    have a := congrArg RCLike.re h1
    simpa only [map_sum, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.one_re] using a
  have h3 := Finset.single_le_sum (f := fun t => ‖U i t‖^2)
    (fun t _ => sq_nonneg _) (mem_univ j)
  have h4 : ‖U i j‖ ^ 2 ≤ 1 := h3.trans_eq h2
  nlinarith only [h4]

theorem compact_unit : IsCompact (unitSet D 𝕜) := by
  have h : Continuous (fun U : Rows D 𝕜 => Matrix.of U) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hc : IsClosed (unitSet D 𝕜) :=
    isClosed_eq (h.matrix_mul h.matrix_conjTranspose) continuous_const
  have ht : IsCompact {U : Rows D 𝕜 | ∀ i j, U i j ∈ closedBall (0 : 𝕜) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _))
  apply ht.of_isClosed_subset hc
  intro U hU i j
  simpa [mem_closedBall] using unit_entry hU i j

end Monitoring.Frame
