import RefineIntegralMeas

/-!
# Stability of the physical operator cap under interval averaging

Testing the average against its own output avoids a choice of matrix norm.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*} [Fintype I]

theorem norm_pair_sq (x y : Occ k → ℂ) :
    ‖star y ⬝ᵥ x‖ ^ 2 ≤ squareMass y * squareMass x := by
  have hr : ‖star y ⬝ᵥ x‖ ≤ ∑ i, ‖y i‖ * ‖x i‖ := by
    simpa only [dotProduct,Pi.star_apply,norm_mul,norm_star] using
      (norm_sum_le (s:=univ) (f:=fun i => star (y i) * x i))
  refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans ?_
  simpa only [squareMass,Complex.normSq_eq_norm_sq] using
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖y i‖) (fun i => ‖x i‖))

theorem cavg_pair (hi : locInt F) (x y : Occ k → ℂ) (u v : ℝ) :
    cavg (fun t => star y ⬝ᵥ (F t *ᵥ x)) u v = star y ⬝ᵥ (mean F u v *ᵥ x) := by
  have hq (i : Occ k) : IntervalIntegrable (fun t => (F t *ᵥ x) i) volume u v := by
    convert IntervalIntegrable.sum univ
      (f:=fun j t => F t i j * x j) (fun j _ => (hi i j u v).mul_const _) using 1
    funext t
    simp only [Finset.sum_apply,Matrix.mulVec,dotProduct]
  rw [show (fun t => star y ⬝ᵥ (F t *ᵥ x)) =
      (fun t => ∑ i, star (y i) * (F t *ᵥ x) i) from rfl,
    cavg_sum (fun i t => star (y i) * (F t *ᵥ x) i) (fun i => (hq i).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [cavg_const_mul]
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,mean_entry]
  rw [cavg_sum (fun j t => F t i j * x j) (fun j => (hi i j u v).mul_const _)]
  simp only [cavg_mul_const]

theorem mean_cap (hi : locInt F) (hb : ∀ t, normCap (F t) B) (u v : ℝ) :
    normCap (mean F u v) B := by
  refine ⟨(hb 0).1,fun x => ?_⟩
  let y := mean F u v *ᵥ x
  have h (t : ℝ) : ‖star y ⬝ᵥ (F t *ᵥ x)‖ ≤ Real.sqrt (squareMass y * (B^2*squareMass x)) :=
    Real.le_sqrt_of_sq_le ((norm_pair_sq _ _).trans
      (mul_le_mul_of_nonneg_left ((hb t).2 x) (mass_zero_le y)))
  have he := cavg_bound h u v
  rw [cavg_pair hi] at he
  change ‖star y ⬝ᵥ y‖ ≤ _ at he
  rw [star_self_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_zero_le _)] at he
  have hn := pow_le_pow_left₀ (mass_zero_le _) he 2
  rw [Real.sq_sqrt (mul_nonneg (mass_zero_le _) (mul_nonneg (sq_nonneg _) (mass_zero_le _))),
      pow_two] at hn
  rcases (mass_zero_le y).eq_or_lt with hy|hy
  · change squareMass y ≤ _
    rw [← hy]
    exact mul_nonneg (sq_nonneg _) (mass_zero_le _)
  exact le_of_mul_le_mul_left hn hy

theorem cap_entry {A : Mat k} (hb : normCap A B) (i j : Occ k) : ‖A i j‖ ≤ B := by
  have h := hb.2 (Pi.single j 1)
  have hm : squareMass (Pi.single j (1 : ℂ)) = 1 := by
    simp [squareMass,Pi.single_apply]
  rw [hm,mul_one,Matrix.mulVec_single_one] at h
  have hh := (single_le_sum (f:=fun z => Complex.normSq (A z j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans h
  rw [Complex.normSq_eq_norm_sq] at hh
  exact le_of_sq_le_sq hh hb.1

theorem locInt_of_cap (hm : entrywise F) (hb : ∀ t, normCap (F t) B) : locInt F :=
  fun i j => interval_bounded (hm i j).aestronglyMeasurable (fun t => cap_entry (hb t) i j)

end Monitoring.Refine
