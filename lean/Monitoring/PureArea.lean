import Monitoring.PurePoint
import Monitoring.RawCharge

/-! Pure Gaussian inputs give the row estimate without the one-leg
hypothesis, at the given order and including the zero temporal term. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

open Components MeasureTheory
variable {Ω C F : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    [Fintype F] [Inhabited F] {a z q T : ℝ}
    {K : Ω → Mat (m+n)} {P : Oriented (m+n)}

theorem from_rows {H : ℝ} (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hp : 0 < a)
    (rows : (∫ ω, boundary m n a (K ω * reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤ 2 * H) :
    (∫ ω, observed m n a (K ω) (reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤ coefficient a * H := by
  letI := hc.probability (unit_reference P)
  let Z := fun ω => K ω * reference P
  let ν := bornMeasure ξ Z
  let g := fun ω => coefficient a / 2 * boundary m n a (Z ω)
  let f := fun ω => observed m n a (K ω) (reference P)
  have hz : entrywise Z := hc.1.product (constant_entries _)
  have hm : entrywise (fun ω => block m n (Z ω)) :=
    fun i j => hz (merge m n (i,j.1)) j.2
  have le : ∀ᵐ ω ∂ν, f ω ≤ g ω := by
    apply (ae_withDensity_iff (measurable_weight hz).ennreal_ofReal).mpr
    filter_upwards [hn] with ω h _
    exact record_bound hp h P
  have hg : Integrable g ν := (boundary_fin hz hp).const_mul _
  have hf : Integrable f ν := by
    refine hg.mono' (entrywise.entropy hp.le hm).aestronglyMeasurable ?_
    filter_upwards [le] with ω hw
    rwa [Real.norm_of_nonneg (show 0 ≤ f ω from trajectory_nn hp (block m n (Z ω)))]
  refine (integral_mono_ae hf hg le).trans ?_
  unfold g
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left rows (half_pos (coefficient_pos hp)).le).trans_eq (by ring)

theorem finite_cut (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 ≤ T)
    (sites : ∀ i, spatial C F ξ (fun ω => K ω * reference P) z q T i) :
    (∫ ω, observed m n a (K ω) (reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤
        coefficient a * charge m (z^exponent a) (T^exponent a) := by
  letI := hc.probability (unit_reference P)
  exact from_rows hc hn hp
    (spatial.boundary_bound ht hd (hc.1.product (constant_entries _)) sites hp)

theorem pure_chain (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 ≤ T)
    (sites : ∀ i, spatial C F ξ (fun ω => K ω * reference P) z q T i) (hz : z < 1) :
    (∫ ω, observed m n a (K ω) (reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤
        coefficient a * (z^exponent a / (1-z^exponent a) + m * T^exponent a) :=
  (finite_cut hc hn hp hd ht sites).trans
    (mul_le_mul_of_nonneg_left
      (charge_le m (Real.rpow_nonneg hd.z0 _)
        (Real.rpow_lt_one hd.z0 hz (exponent_mem hp).1)
        (Real.rpow_nonneg ht _)) (coefficient_pos hp).le)

end Monitoring.Pure
