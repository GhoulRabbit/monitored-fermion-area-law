import TwistFamilies
import CovMain
import BoostLoss

/-! The moment obtained from the two-copy expansion controls the
Schmidt tail of the physical output. This avoids the dimension factor
from translating a one-leg bound into an occupation bound. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {ξ : Measure Ω} {k m n : ℕ} {b r : ℝ}

theorem excitation_integrable [IsFiniteMeasure ξ] {M : Ω → Matrix (Occ k) J ℂ}
    {t : Ω → Data k} (hm : entrywise M) (ht : Measurable t) :
    Integrable (fun ω => Sector.excitations (t ω).1 (M ω)) ξ := by
  have hp := (matrix_entries ht.fst).adjoint.product hm
  have hq (I : Occ k) : Measurable (fun ω => probabilities (t ω).1 (M ω) I) :=
    Finset.measurable_sum _ fun j _ => (hp I j).norm.pow_const 2
  have hf : Measurable (fun ω => Sector.excitations (t ω).1 (M ω)) :=
    (Finset.measurable_sum _ fun I _ => (hq I).const_mul (I.card:ℝ)).div
      (measurable_weight hm)
  refine (integrable_const (k:ℝ)).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (excitation_nn _ _)]
    exact excitation_le _ _

theorem tilt_of_gen (P : Oriented k) (Y : Matrix (Occ k) J ℂ) (r : ℝ) :
    tilted (probabilities P (Clip.normalize Y)) (1+r⁻¹) = gen P Y r⁻¹ := by
  rw [tilted,gen]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {K : Ω → Mat (m+n)} {t : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) J ℂ}

theorem transfer_exponential (hc : complete ξ K) (ht : Measurable t)
    (hy : probabilityWeight Y = 1) (hb : 0 < b) (hu : b ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1)
    (moment : (∫ ω, gen (t ω).1 (K ω * Y) r⁻¹ ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      exp (6*((m+n:ℕ):ℝ)*r)) :
    (∫ ω, observed m n b (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      (∫ ω, vacuum m n b (t ω) ∂bornMeasure ξ (fun ω => K ω * Y)) +
        8 * ((m+n:ℕ):ℝ) * r^b := by
  letI := hc.probability hy
  let P := bornMeasure ξ (fun ω => K ω * Y)
  let p := fun ω => probabilities (t ω).1 (Clip.normalize (K ω * Y))
  have he := hc.1.product (constant_entries Y)
  have hpos : ∀ᵐ ω ∂P, 0 < probabilityWeight (K ω * Y) := Sector.weight_positive he
  have hsum : ∀ᵐ ω ∂P, ∑ B, p ω B = 1 := by
    filter_upwards [hpos] with ω h
    exact (probabilities_sum _ _).trans (normalize_one h)
  have hp (ω : Ω) (B : Occ (m+n)) : 0 ≤ p ω B :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hc' : ∀ᵐ ω ∂P, 0 < loss b (p ω) ∧
      observed m n b (K ω) Y ≤ vacuum m n b (t ω) +
        Real.log (loss b (p ω)) / (1-b) := by
    filter_upwards [hpos] with ω h using physical_cost hb hu (t ω).1 h
  have hf : ∀ B, Integrable (fun ω => p ω B) P := by
    intro B
    have hz : entrywise (fun ω => Clip.normalize (K ω * Y)) := by
      intro i j
      exact (Complex.continuous_ofReal.measurable.comp
        (measurable_weight he).sqrt.inv).mul (he i j)
    have hm := (matrix_entries ht.fst).adjoint.product hz
    have hm' : Measurable (fun ω => p ω B) :=
      Finset.measurable_sum _ fun j _ => (hm B j).norm.pow_const 2
    apply (integrable_const (1:ℝ)).mono' hm'.aestronglyMeasurable
    filter_upwards [hsum] with ω h
    rw [Real.norm_of_nonneg (hp ω B),← h]
    exact single_le_sum (fun I _ => hp ω I) (mem_univ B)
  have htilt := tilt_integrable p hf (1+r⁻¹)
  have hlo : ∀ᵐ ω ∂P, 1 ≤ tilted (p ω) (1+r⁻¹) := by
    filter_upwards [hsum] with ω h
    exact h.ge.trans (sum_le_sum fun B _ => le_mul_of_one_le_right (hp ω B)
      (one_le_pow₀ (le_add_of_nonneg_right (inv_nonneg.mpr hr.le))))
  have ho : Integrable (fun ω => observed m n b (K ω) Y) P := by
    apply entropy_integrable hb hu
    intro i j
    exact he (merge m n (i,j.1)) j.2
  have hv : Integrable (fun ω => vacuum m n b (t ω)) P := by
    simp_rw [slab_entropy]
    apply entropy_integrable hb hu
    intro i j
    exact matrix_entries ht.fst (merge m n (i,j)) ∅
  have hh := mean_excess hb hu hr hr' _ _ ho hv p
    (Filter.Eventually.of_forall hp) hsum (hc'.mono (fun _ h => h.1))
    htilt (lower_log one_pos hlo htilt) (by simpa only [p,tilt_of_gen,Fintype.card_fin] using moment)
    (hc'.mono (fun _ h => h.2))
  simpa only [Fintype.card_fin] using hh

end Monitoring.Twist