import TwistTail

/-! Control of the covariance comparison by a per-site occupation bound. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b H : ℝ}

theorem discrepancy_moment (hc : complete ξ K) (ht : Measurable u)
    (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1) (he : 0 < e)
    (moment : (∫ ω, Sector.excitations (u ω).1 (K ω * Y) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      ((m+n:ℕ):ℝ)*e) :
    (∫ ω, ∑ i, discrepancy m n (u ω).1 (K ω * Y) i ^ b
      ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*((m+n:ℕ):ℝ) * (4*e)^b := by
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
  have hi := Twist.excitation_integrable (ξ:=ν) hz ht
  refine le_trans (integral_mono_ae hx (hi.const_mul 8) ?_) ?_
  · filter_upwards [Sector.weight_positive (ξ:=ξ) hz] with ω hw
    exact cut_error (u ω).1 (K ω * Y) hw (left m n) (right m n)
  rw [integral_const_mul]
  linarith

theorem proxy_moment (hc : complete ξ K)
    (ht : Measurable u) (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1/2) (hv : vacuumFormula m n b)
    (he : 0 < e)
    (moment : (∫ ω, Sector.excitations (u ω).1 (K ω * Y) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      ((m+n:ℕ):ℝ)*e)
    (rows : (∫ ω, boundary m n b (K ω * Y) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*H) :
    (∫ ω, vacuum m n b (u ω) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient b * H + prefactor b * ((m+n:ℕ):ℝ) * (e)^b := by
  let ν := bornMeasure ξ (fun ω => K ω * Y)
  letI := hc.probability hy
  have cp : 0 ≤ coefficient b/2 := (half_pos (coefficient_pos hb)).le
  let f := fun ω => boundary m n b (K ω * Y)
  let g := fun ω => ∑ i, discrepancy m n (u ω).1 (K ω * Y) i ^ b
  have fin : Integrable f ν := boundary_fin (hc.1.product (constant_entries Y)) hb
  have err : Integrable g ν := discrepancy_fin (hc.1.product (constant_entries Y)) ht hb
  have ed := discrepancy_moment hc ht hy hb (by linarith) he moment
  have ig : Integrable (fun ω => vacuum m n b (u ω)) ν := by
    simp_rw [slab_entropy]
    apply entropy_integrable hb hu
    intro i j
    exact matrix_entries ht.fst (merge m n (i,j)) ∅
  calc
    _ ≤ ∫ ω, coefficient b/2 * (f ω + g ω) ∂ν := by
      apply integral_mono ig ((fin.add err).const_mul _)
      intro ω
      apply ((hv (u ω).1).trans (reference_entropy m n (u ω).1 hb)).trans
      apply mul_le_mul_of_nonneg_left _ cp
      simp only [Pi.add_apply,f,g,boundary,← sum_add_distrib]
      exact sum_le_sum fun i _ => row_power_error hb hu (across m n (K ω * Y) i)
        (across m n (reference (u ω).1) i)
    _ = coefficient b/2 * ((∫ ω, f ω ∂ν) + ∫ ω, g ω ∂ν) := by
      rw [integral_const_mul,integral_add fin err]
    _ ≤ coefficient b/2 * (2*H + 2*((m+n:ℕ):ℝ)*(4*e)^b) :=
      mul_le_mul_of_nonneg_left (add_le_add rows ed) cp
    _ = _ := by rw [mul_add,coeff_error hu he]; ring

end Monitoring.Covariance