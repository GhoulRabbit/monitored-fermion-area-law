import Monitoring.EnergyGrid
import Monitoring.FormSolved
import Mathlib.MeasureTheory.Function.L2Space

/-! From local L² comparisons to a measurable normal form. The comparison
takes place in the Hilbert space of square-integrable matrix entries.
The selection argument uses the smaller, coordinate supremum norm. -/
noncomputable section
namespace Monitoring.Frame
open MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {k : ℕ}

abbrev MatrixError (k : ℕ) (ξ : Measure Ω) :=
  Lp (EuclideanSpace ℂ (Occ k × Occ k)) 2 ξ

theorem error_norm {D : Ω → RecordRows k} (x : MatrixError k ξ)
    (hx : ∀ᵐ ω ∂ξ, ∀ i j, D ω i j = x ω (i,j)) :
    eLpNorm D 2 ξ ≤ ENNReal.ofReal ‖x‖ := by
  rw [ofReal_norm_eq_enorm,Lp.enorm_def]
  apply eLpNorm_mono_ae
  filter_upwards [hx] with ω hw
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  rw [hw i j]
  exact PiLp.norm_apply_le _ _

theorem matrix_error_limit {D : ℕ → Ω → RecordRows k}
    {x : ℕ → MatrixError k ξ} {c T : ℝ} {δ R : ℕ → ℝ}
    (hx : ∀ n, ∀ᵐ ω ∂ξ, ∀ i j, D n ω i j = x n ω (i,j))
    (hc : 0 ≤ c) (hd : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ n, TimeGrid.reaches (x n) c T (δ n) (R n)) :
    Tendsto (fun n => eLpNorm (D n) 2 ξ) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (TimeGrid.reaches.limit hc hd hδ hR ha)
  rw [ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => error_norm (x n) (hx n))

/-- The intermediate field G can be a reference Euler scheme, or the
limiting field itself when the comparison is made on the exact solution. -/
theorem measurable_grid_normal_form
    {F G : ℕ → Ω → RecordRows k} {K : Ω → Mat k}
    {x : ℕ → MatrixError k ξ} {c T : ℝ} {δ R : ℕ → ℝ}
    (hk : entrywise K)
    (hm : ∀ n, AEStronglyMeasurable (F n) ξ)
    (hg : ∀ n, AEStronglyMeasurable (G n) ξ)
    (hw : ∀ n, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
      (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ F n ω = rowsOf (runWord w 0))
    (hx : ∀ n, ∀ᵐ ω ∂ξ, ∀ i j, F n ω i j - G n ω i j = x n ω (i,j))
    (hc : 0 ≤ c) (hd : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ n, TimeGrid.reaches (x n) c T (δ n) (R n))
    (hG : Tendsto (fun n => eLpNorm (G n - (fun ω => rowsOf (K ω))) 2 ξ) atTop (𝓝 0)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) := by
  apply measurable_quadratic_normal_form hk hm hw
  have h := (matrix_error_limit (D := fun n => F n - G n) (x := x) hx hc hd hδ hR ha).add hG
  rw [zero_add] at h
  have hK : Measurable (fun ω => rowsOf (K ω)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hk i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) ?_
  intro n
  have he := eLpNorm_add_le ((hm n).sub (hg n)) ((hg n).sub hK.aestronglyMeasurable)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  rw [sub_add_sub_cancel] at he
  exact he

end Monitoring.Frame
