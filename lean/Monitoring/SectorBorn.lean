import Monitoring.SectorAverage

/-! Only the first moment of the singular ratios remains as a
probabilistic hypothesis in the low-order entropy comparison. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
open scoped ENNReal
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b : ℝ}

theorem weight_positive {M : Ω → Matrix (Occ k) E ℂ}
    (hm : entrywise M) :
    ∀ᵐ ω ∂bornMeasure ξ M, 0 < probabilityWeight (M ω) := by
  apply (ae_withDensity_iff (measurable_weight hm).ennreal_ofReal).mpr
  exact Filter.Eventually.of_forall fun ω h =>
    (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h))

theorem measured_of_ratio (hk : recordedBound ξ K 1) (hs : Measurable s)
    (ht : Measurable t) (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1)
    (first : (∫ ω, ∑ i, ratios (t ω) i ∂bornMeasure ξ (fun ω => K ω * X)) ≤ (k:ℝ)*e) :
    Measured (bornMeasure ξ (fun ω => K ω * X)) e K X s t := by
  have he : ∀ᵐ ω ∂bornMeasure ξ (fun ω => K ω * X),
      K ω = (s ω:ℂ) • normal chainMajorana (t ω) :=
    (withDensity_absolutelyContinuous _ _).ae_le eq
  exact ⟨ht,he,weight_positive (hk.1.product (constant_entries X)),first,
    sector_integrable hk hs ht eq hx,fun j _ => (sector_average hk hs ht eq hx j).2⟩

variable {A : Ω → Mat (m+n)} {Y : Matrix (Occ (m+n)) E ℂ} {u : Ω → Data (m+n)}

theorem entropy_of_ratio (hk : recordedBound ξ A 1) (hs : Measurable s)
    (ht : Measurable u) (eq : ∀ᵐ ω ∂ξ, A ω = (s ω:ℂ) • normal chainMajorana (u ω))
    (hx : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1/2) (he : 0 < e) (he' : e ≤ 1)
    [IsProbabilityMeasure (bornMeasure ξ (fun ω => A ω * Y))]
    (first : (∫ ω, ∑ i, ratios (u ω) i ∂bornMeasure ξ (fun ω => A ω * Y))
       ≤ ((m+n:ℕ):ℝ)*e)
    (ho : Integrable (fun ω => observed m n b (A ω) Y) (bornMeasure ξ (fun ω => A ω * Y)))
    (hv : Integrable (fun ω => vacuum m n b (u ω)) (bornMeasure ξ (fun ω => A ω * Y))) :
    (∫ ω, observed m n b (A ω) Y ∂bornMeasure ξ (fun ω => A ω * Y)) ≤
      (∫ ω, vacuum m n b (u ω) ∂bornMeasure ξ (fun ω => A ω * Y))
        + 6 * ((m+n:ℕ):ℝ) * e^b :=
  measured_tail hb hu he he' (measured_of_ratio hk hs ht eq hx first) ho hv

end Monitoring.Sector
