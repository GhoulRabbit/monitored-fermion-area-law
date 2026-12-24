import Monitoring.FlipCost

/-! Both first moments follow from an integrated estimate for each row.
The maximum is inside the integral, before any averaging over records. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b T : ℝ}

theorem larger_measurable (hk : entrywise K) (ht : Measurable t)
    (X : Matrix (Occ k) E ℂ) :
    Measurable (fun ω => larger (t ω) (K ω * X)) := by
  have hy := hk.product (constant_entries X)
  have hp := (matrix_entries ht.fst).adjoint.product hy
  have hm (I : Occ k) : Measurable (fun ω => probabilities (t ω).1 (K ω * X) I) :=
    Finset.measurable_sum _ fun j _ => (hp I j).norm.pow_const 2
  exact ((Finset.measurable_sum _ fun I _ => (hm I).const_mul (I.card:ℝ)).div
    (measurable_weight hy)).max (Finset.measurable_sum _ fun i _ => ratio_measurable ht i)

def rowCost (X : Matrix (Occ k) E ℂ) (K : Mat k) (a : Mode k) :=
  radius (coupling K (X * Xᴴ) a)

def rowControl (ξ : Measure Ω) (K : Ω → Mat k) (X : Matrix (Occ k) E ℂ) (T : ℝ) : Prop :=
  ∀ a, Integrable (fun ω => rowCost X (K ω) a) ξ ∧
    (∫ ω, rowCost X (K ω) a ∂ξ) ≤ Real.sqrt (2*k) * T

def price (k : ℕ) (T : ℝ) := min 1 (Real.sqrt (2*k) * T)

theorem flip_average (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (t ω))
    (rows : rowControl ξ K X T) [IsProbabilityMeasure (bornMeasure ξ (fun ω => K ω * X))] :
    Integrable (fun ω => larger (t ω) (K ω * X)) (bornMeasure ξ (fun ω => K ω * X)) ∧
    (∫ ω, larger (t ω) (K ω * X) ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      (k:ℝ) * price k T := by
  let g := fun ω => (∑ a, rowCost X (K ω) a) / 2
  have hg : Integrable g ξ :=
    (integrable_finset_sum univ fun a _ => (rows a).1).div_const 2
  have av : (∫ ω, g ω ∂ξ) ≤ (k:ℝ) * (Real.sqrt (2*k) * T) := by
    unfold g
    rw [integral_div,integral_finset_sum _ fun a _ => (rows a).1]
    calc
      _ ≤ (∑ _a : Mode k, Real.sqrt (2*k) * T) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun a _ => (rows a).2) (by norm_num)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mode_card]; push_cast; ring
  have h := under_born (hk.product (constant_entries X)) (larger_measurable hk ht X)
    (fun _ => larger_nn _ _) hg (eq.mono fun _ h => larger_price h X)
  refine ⟨h.1,?_⟩
  rw [price,mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min ?_ (h.2.trans av)
  simpa using integral_mono h.1 (integrable_const (k:ℝ)) (fun ω => larger_le (t ω) (K ω * X))

theorem ratio_average (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (t ω))
    (rows : rowControl ξ K X T) [IsProbabilityMeasure (bornMeasure ξ (fun ω => K ω * X))] :
    (∫ ω, ∑ i, ratios (t ω) i ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      (k:ℝ) * price k T := by
  have h := flip_average hk ht eq rows
  exact (integral_mono (ratios_linear ht) h.1 (fun _ => le_max_right _ _)).trans h.2

end Monitoring.Sector
