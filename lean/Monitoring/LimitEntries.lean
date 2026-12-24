import Monitoring.LimitHilbert

/-! Completeness entails a square-integrability bound on every entry.
Convergence in the matrix L² norm implies entrywise L² convergence. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}
variable {K : Ω → Mat k} {B : ℕ → Ω → Mat k}

def strong (ξ : Measure Ω) (B : ℕ → Ω → Mat k) (K : Ω → Mat k) : Prop :=
  Tendsto (fun r => eLpNorm ((fun ω => rowsOf (B r ω)) - fun ω => rowsOf (K ω)) 2 ξ)
    atTop (𝓝 0)

def square (ξ : Measure Ω) (K : Ω → Mat k) : Prop :=
  ∀ i j, MemLp (fun ω => K ω i j) 2 ξ

theorem entries_L2 (h : complete ξ K) : square ξ K := by
  intro i j
  apply (memLp_two_iff_integrable_sq_norm (h.1 i j).aestronglyMeasurable).mpr
  refine (h.2 j j).1.re.mono' (((h.1 i j).norm.pow_const 2).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  change ‖‖K ω i j‖ ^ 2‖ ≤ (((K ω)ᴴ * K ω) j j).re
  rw [Real.norm_of_nonneg (sq_nonneg _),Matrix.mul_apply,Complex.re_sum]
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact single_le_sum (f:=fun l => ‖K ω l j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem strong.coordinate (h : strong ξ B K) (i j : Occ k) :
    Tendsto (fun r => eLpNorm ((fun ω => B r ω i j) - fun ω => K ω i j) 2 ξ)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) ?_
  intro r
  apply eLpNorm_mono_ae
  apply Eventually.of_forall
  intro ω
  let A := rowsOf (B r ω) - rowsOf (K ω)
  exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

theorem strong.entries (h : strong ξ B K) (hb : ∀ r, square ξ (B r))
    (hk : entrywise K) : square ξ K :=
  fun i j => mem_at_limit (fun r => hb r i j) (hk i j) (h.coordinate i j)

theorem row_measurable {A : Ω → Mat k} (h : entrywise A) :
    Measurable (fun ω => rowsOf (A ω)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h i)

theorem strong.in_measure (h : strong ξ B K) (hb : ∀ r, entrywise (B r))
    (hk : entrywise K) : converges ξ B K :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (fun r => (row_measurable (hb r)).aestronglyMeasurable)
    (row_measurable hk).aestronglyMeasurable h

end Monitoring.Approximation
