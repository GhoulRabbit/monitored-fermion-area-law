import Monitoring.FlipReadout

/-! The one-leg estimate with a finite spectator gives both estimates
for the physical output. The auxiliary space has exactly 2k coordinates. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
open scoped ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b T : ℝ}

def amplified (ξ : Measure Ω) (K : Ω → Mat k) (T : ℝ) : Prop :=
  ∀ a (Y : Auxiliary k),
    Integrable (fun ω => schmidtSum (readout a (K ω) Y)) ξ ∧
      (∫ ω, schmidtSum (readout a (K ω) Y) ∂ξ) ≤ T * schmidtSum Y

theorem row_measurable (hk : entrywise K) (X : Matrix (Occ k) E ℂ) (a : Mode k) :
    Measurable (fun ω => rowCost X (K ω) a) := by
  have hel (b : Mode k) : Measurable (fun ω => coupling (K ω) (X * Xᴴ) a b) := by
    have hm := (((hk.adjoint.product (constant_entries (chainMajorana a))).product
      hk).product (constant_entries (chainMajorana b))).product (constant_entries (X * Xᴴ))
    exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ => hm i i)
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun b _ => (hel b).pow_const 2)

theorem row_from_amplified (hk : entrywise K) (ha : amplified ξ K T)
    (hx : probabilityWeight X = 1) : rowControl ξ K X T := by
  intro a
  have h := ha a (witness a (X * Xᴴ))
  have hle : ∀ ω, rowCost X (K ω) a ≤ schmidtSum (readout a (K ω) (witness a (X * Xᴴ))) :=
    fun ω => row_readout a (K ω) X
  have hi : Integrable (fun ω => rowCost X (K ω) a) ξ := by
    refine h.1.mono' (row_measurable hk X a).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (show 0 ≤ rowCost X (K ω) a from radius_nonneg _)]
    exact hle ω
  refine ⟨hi, (integral_mono hi h.1 hle).trans (h.2.trans_eq ?_)⟩
  rw [witness_cost a (posSemidef_self_mul_conjTranspose X),← probabilityWeight,hx,
    mul_one,mul_comm]

theorem one_leg_transfer (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (t ω))
    (ha : amplified ξ K T) (hx : probabilityWeight X = 1)
    [IsProbabilityMeasure (bornMeasure ξ (fun ω => K ω * X))] :
    Integrable (fun ω => larger (t ω) (K ω * X)) (bornMeasure ξ (fun ω => K ω * X)) ∧
    (∫ ω, larger (t ω) (K ω * X) ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      (k:ℝ) * price k T :=
  flip_average hk ht eq (row_from_amplified hk ha hx)

theorem physical_ratios (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (t ω))
    (ha : amplified ξ K T) (hx : probabilityWeight X = 1)
    [IsProbabilityMeasure (bornMeasure ξ (fun ω => K ω * X))] :
    (∫ ω, ∑ i, ratios (t ω) i ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      (k:ℝ) * price k T :=
  ratio_average hk ht eq (row_from_amplified hk ha hx)

end Monitoring.Sector
