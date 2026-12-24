import Monitoring.LimitComplete
import Monitoring.EnergySelect
import Monitoring.LimitArea

/-! A local error criterion and the allowed finite products. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}
variable {K : Ω → Mat k} {B : ℕ → Ω → Mat k}

def grid (ξ : Measure Ω) (B : ℕ → Ω → Mat k) (K : Ω → Mat k) : Prop :=
  ∃ (x : ℕ → MatrixError k ξ) (c t : ℝ) (δ R : ℕ → ℝ),
    (∀ r, ∀ᵐ ω ∂ξ, ∀ i j, B r ω i j - K ω i j = x r ω (i,j)) ∧
    0 ≤ c ∧ (∀ r, 0 ≤ δ r) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 0) ∧
    ∀ r, TimeGrid.localGrid (x r) c t (δ r) (R r)

theorem grid.strong (h : grid ξ B K) : strong ξ B K := by
  obtain ⟨x,c,t,δ,R,hx,hc,hd,hδ,hR,ha⟩ := h
  have hR' : Tendsto (fun n => 4 * R n) atTop (𝓝 0) := by
    simpa using hR.const_mul 4
  exact matrix_error_limit (x := x)
    (D := fun n => (fun ω => rowsOf (B n ω)) - fun ω => rowsOf (K ω)) hx
    (show 0 ≤ 4*c by positivity) hd hδ hR' (fun n => (ha n).reaches_grid)

def words (ξ : Measure Ω) (B : ℕ → Ω → Mat k) : Prop :=
  ∀ r, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
    (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ B r ω = runWord w 0

theorem words.normal (h : words ξ B) (r : ℕ) :
    ∀ᵐ ω ∂ξ, rowsOf (B r ω) ∈ closure (admits chainMajorana) := by
  filter_upwards [h r] with ω hw
  obtain ⟨w,ha,he⟩ := hw
  rw [he]
  exact quadratic_word (majorana_normal_form _) ha


end Monitoring.Approximation
