import Monitoring.CovMeasure

/-! Measurable and integrable cross-cut quantities for arbitrary inputs. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {s : Ω → ℝ} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b T H : ℝ}

def boundary (m n : ℕ) (b : ℝ) (Z : Matrix (Occ (m+n)) E ℂ) :=
  ∑ i, radius (across m n Z i)^exponent b

theorem boundary_fin [IsFiniteMeasure ξ] {Z : Ω → Matrix (Occ (m+n)) E ℂ}
    (hz : entrywise Z) (hb : 0 < b) :
    Integrable (fun ω => boundary m n b (Z ω)) ξ := by
  apply integrable_finset_sum
  intro i _
  have hr : Measurable (fun ω => radius (across m n (Z ω) i)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ =>
      (corr_measurable hz (left m n i) (right m n j)).pow_const 2)
  refine (integrable_const (1:ℝ)).mono' (hr.pow_const (exponent b)).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)]
  exact Real.rpow_le_one (radius_nonneg _) (radius_le m n (Z ω) i) (exponent_mem hb).1.le

theorem discrepancy_measurable {Z : Ω → Matrix (Occ (m+n)) E ℂ}
    (hz : entrywise Z) (ht : Measurable u) (i : Mode m) :
    Measurable (fun ω => discrepancy m n (u ω).1 (Z ω) i) :=
  Finset.measurable_sum _ fun j _ =>
    ((corr_measurable (ref_measurable ht) (left m n i) (right m n j)).sub
      (corr_measurable hz (left m n i) (right m n j))).pow_const 2

theorem discrepancy_fin [IsFiniteMeasure ξ] {Z : Ω → Matrix (Occ (m+n)) E ℂ}
    (hz : entrywise Z) (ht : Measurable u) (hb : 0 < b) :
    Integrable (fun ω => ∑ i, discrepancy m n (u ω).1 (Z ω) i ^ b) ξ := by
  apply integrable_finset_sum
  intro i _
  refine (integrable_const ((4:ℝ)^b)).mono'
    ((discrepancy_measurable hz ht i).pow_const b).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ω
  have hn := discrepancy_nonneg m n (u ω).1 (Z ω) i
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
  exact Real.rpow_le_rpow hn (discrepancy_le _ _ _ _ _) hb.le

theorem discrepancy_mean (hc : complete ξ K) (ht : Measurable u)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (u ω))
    (ha : amplified ξ K T) (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1) (he : 0 < Sector.price (m+n) T) :
    (∫ ω, ∑ i, discrepancy m n (u ω).1 (K ω * Y) i ^ b
      ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*((m+n:ℕ):ℝ) * (4*Sector.price (m+n) T)^b := by
  letI := hc.probability hy
  let ν := bornMeasure ξ (fun ω => K ω * Y)
  let x := fun ω => discrepancy m n (u ω).1 (K ω * Y)
  have hz := hc.1.product (constant_entries Y)
  have sz : (Fintype.card (Mode m):ℝ) ≤ 2*((m+n:ℕ):ℝ) := by
    rw [mode_card]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_add_right m n)
  have hx : Integrable (fun ω => ∑ i, x ω i) ν := by
    simpa only [x, Real.rpow_one] using (discrepancy_fin (ξ:=ν) hz ht one_pos)
  refine expected_power_sum hb hu (mul_pos (by norm_num : (0:ℝ)<4) he) sz x
    (Filter.Eventually.of_forall fun ω i => discrepancy_nonneg _ _ _ _ _) hx
    (discrepancy_fin hz ht hb) ?_
  obtain ⟨hi, h⟩ := one_leg_transfer hc.1 ht eq ha hy
  refine le_trans (integral_mono_ae hx (hi.const_mul 8) ?_) ?_
  · filter_upwards [weight_positive (ξ:=ξ) hz] with ω hw
    exact (cut_error (u ω).1 (K ω * Y) hw (left m n) (right m n)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  rw [integral_const_mul]
  linarith

end Monitoring.Covariance
