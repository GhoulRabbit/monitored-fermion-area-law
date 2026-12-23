import Monitoring.SelectionFrame
import Monitoring.MajoranaEntries

/-! Reachability of the normal form as a closed condition.
The orthogonal matrices in the frame data have no determinant restriction. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Set MeasureTheory

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

abbrev Box (k : ℕ) := Fin k → Set.Icc (0 : ℝ) 1

def occDiag (r : Box k) : Operator (Occ k) :=
  diagonal fun a => ∏ j ∈ a, ((r j).val : ℂ)

theorem continuous_occ : Continuous (occDiag (k := k)) := by
  apply continuous_matrix
  intro a b
  by_cases h : a = b
  · subst b
    simp only [occDiag,diagonal_apply_eq]
    exact continuous_finset_prod _ fun j _ =>
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply j))
  simp only [occDiag,diagonal_apply_ne _ h]
  exact continuous_const

abbrev Parameters (W : I → Operator (Occ k)) := ↥(frames W) × ↥(frames W) × Box k

variable (W : I → Operator (Occ k))

def normal (t : Parameters W) : Operator (Occ k) :=
  Matrix.of t.1.val.1 * occDiag t.2.2 * (Matrix.of t.2.1.val.1)ᴴ

def entries (t : Parameters W) : Rows (Occ k) ℂ := fun a b => normal W t a b

theorem continuous_normal : Continuous (normal W) := by
  have U : Continuous (fun z : ↥(frames W) => Matrix.of z.val.1) :=
    cont_first.comp continuous_subtype_val
  exact ((U.comp continuous_fst).matrix_mul
    (continuous_occ.comp (continuous_snd.comp continuous_snd))).matrix_mul
      (U.comp (continuous_fst.comp continuous_snd)).matrix_conjTranspose

theorem continuous_entries : Continuous (entries W) :=
  continuous_pi fun a => continuous_pi fun b => (continuous_normal W).matrix_elem a b

theorem closed_forms : IsClosed (range (entries W)) := by
  letI : CompactSpace ↥(frames W) := isCompact_iff_compactSpace.mp (compact_frames W)
  exact (isCompact_range (continuous_entries W)).isClosed

theorem forms_lift {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Rows (Occ k) ℂ}
    (hm : Measurable M) :
    ∃ t : Ω → Parameters W, Measurable t ∧
      ∀ ω, M ω ∈ closure (range (entries W)) → entries W (t ω) = M ω := by
  letI : CompactSpace ↥(frames W) := isCompact_iff_compactSpace.mp (compact_frames W)
  letI : Nonempty ↥(frames W) := Set.nonempty_coe_sort.mpr (frames_nonempty W)
  rw [(closed_forms W).closure_eq]
  letI : BorelSpace (Change (Occ k) I) := by unfold Change Rows; infer_instance
  letI : BorelSpace ↥(frames W) := by infer_instance
  letI : BorelSpace (Box k) := by unfold Box; infer_instance
  letI : BorelSpace (Parameters W) := by unfold Parameters; infer_instance
  exact compact_lift_on_range (continuous_entries W) hm

end Monitoring.Frame
