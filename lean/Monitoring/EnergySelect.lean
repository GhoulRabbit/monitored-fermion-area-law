import Monitoring.EnergyCompare
import Monitoring.EnergyPast

/-! A finite product at each resolution and local consistency estimates
against the target suffice. No convergence of a reference scheme is
assumed in this statement. -/
noncomputable section
namespace Monitoring.Frame
open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {k : ℕ}

theorem local_grid_normal_form
    {F : ℕ → Ω → RecordRows k} {K : Ω → Mat k}
    {x : ℕ → MatrixError k ξ} {c T : ℝ} {δ R : ℕ → ℝ}
    (hk : entrywise K)
    (hm : ∀ n, AEStronglyMeasurable (F n) ξ)
    (hw : ∀ n, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
      (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ F n ω = rowsOf (runWord w 0))
    (hx : ∀ n, ∀ᵐ ω ∂ξ, ∀ i j, F n ω i j - K ω i j = x n ω (i,j))
    (hc : 0 ≤ c) (hd : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ n, TimeGrid.localGrid (x n) c T (δ n) (R n)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) := by
  have hR' : Tendsto (fun n => 4 * R n) atTop (𝓝 0) := by
    simpa using hR.const_mul 4
  exact measurable_quadratic_normal_form hk hm hw
    (matrix_error_limit (x := x) (D := fun n => F n - fun ω => rowsOf (K ω)) hx
      (show 0 ≤ 4*c by positivity) hd hδ hR' (fun n => (ha n).reaches_grid))

end Monitoring.Frame
