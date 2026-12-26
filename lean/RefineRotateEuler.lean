import RefineResidual

/-! # Exact and Euler spectral pulses driven by the same real innovation. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

open scoped ComplexConjugate

theorem square_from_self (hm : entrywise K)
    (hg : ∀ j, Integrable (fun ω => ((K ω)ᴴ * K ω) j j) ξ) : square ξ K := by
  intro i j
  apply (memLp_two_iff_integrable_sq_norm (hm i j).aestronglyMeasurable).mpr
  refine (hg j).re.mono' (((hm i j).norm.pow_const 2).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  change ‖‖K ω i j‖ ^ 2‖ ≤ (((K ω)ᴴ * K ω) j j).re
  rw [Real.norm_of_nonneg (sq_nonneg _),Matrix.mul_apply,Complex.re_sum]
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact single_le_sum (f:=fun l => ‖K ω l j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem reverse_gram (ξ : Measure Ω) (K L : Ω → Mat k) (i j : Occ k) :
    ‖cross ξ K L i j - (1:Mat k) i j‖ = ‖cross ξ L K j i - (1:Mat k) j i‖ := by
  have he : (cross ξ L K)ᴴ = cross ξ K L := by
    ext a b
    simp only [conjTranspose_apply,cross_apply,Complex.star_def,← integral_conj]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change ((L ω)ᴴ * K ω)ᴴ a b = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← he,← norm_star (cross ξ L K j i - (1:Mat k) j i),star_sub]
  have ho : star ((1:Mat k) j i) = (1:Mat k) i j := by
    rw [← conjTranspose_apply,conjTranspose_one]
  rw [ho,conjTranspose_apply]

theorem rotate_product {U : Mat k} (hu : Uᴴ * U = 1) (d b : Occ k → ℂ) :
    (Bond.rotate U d)ᴴ * Bond.rotate U b = Bond.rotate U (fun i => star (d i) * b i) := by
  have he : (Bond.rotate U d)ᴴ = Bond.rotate U (fun i => star (d i)) := by
    simp only [Bond.rotate,conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose,
      Matrix.mul_assoc]
    rfl
  rw [he,rotate_mul hu]

theorem rotate_mixed_estimate {U : Mat k} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    {d b : Ω → Occ k → ℂ}
    (hi : ∀ i, Integrable (fun ω => star (d ω i) * b ω i) ξ)
    (hb : ∀ i, ‖(∫ ω, star (d ω i) * b ω i ∂ξ) - 1‖ ≤ e) (i j : Occ k) :
    Integrable (fun ω => ((Bond.rotate U (d ω))ᴴ * Bond.rotate U (b ω)) i j) ξ ∧
    ‖cross ξ (fun ω => Bond.rotate U (d ω)) (fun ω => Bond.rotate U (b ω)) i j -
      (1:Mat k) i j‖ ≤ e := by
  simp only [cross_apply,rotate_product hu]
  have hr := rotate_integral (z:=fun ω r => star (d ω r) * b ω r) U hi i j
  rw [hr.2]
  exact ⟨hr.1,rotate_bound_mean hv hb i j⟩


end Monitoring.Refine
