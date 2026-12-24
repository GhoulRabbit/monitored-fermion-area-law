import Monitoring.CovMean

/-! From the entropy formula for the frame vacuum and a row moment
bound to the conditional area estimate on a physical input. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {s : Ω → ℝ} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b T H : ℝ}

theorem proxy_bound (hl : 0 < m+n) (hc : complete ξ K)
    (ht : Measurable u) (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (u ω))
    (ha : amplified ξ K T) (hT : 0 < T) (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1/2) (hv : vacuumFormula m n b)
    (rows : (∫ ω, boundary m n b (K ω * Y) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*H) :
    (∫ ω, vacuum m n b (u ω) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient b * H + prefactor b * ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^b := by
  let ν := bornMeasure ξ (fun ω => K ω * Y)
  letI := hc.probability hy
  have he : 0 < Sector.price (m+n) T := by
    have h : 0 < ((m+n:ℕ):ℝ) := by exact_mod_cast hl
    exact lt_min one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos h)) hT)
  have cp : 0 ≤ coefficient b/2 := (half_pos (coefficient_pos hb)).le
  let f := fun ω => boundary m n b (K ω * Y)
  let g := fun ω => ∑ i, discrepancy m n (u ω).1 (K ω * Y) i ^ b
  have fin : Integrable f ν := boundary_fin (hc.1.product (constant_entries Y)) hb
  have err : Integrable g ν := discrepancy_fin (hc.1.product (constant_entries Y)) ht hb
  have ed := discrepancy_mean hc ht eq ha hy hb (by linarith) he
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
    _ ≤ coefficient b/2 * (2*H + 2*((m+n:ℕ):ℝ)*(4*Sector.price (m+n) T)^b) :=
      mul_le_mul_of_nonneg_left (add_le_add rows ed) cp
    _ = _ := by rw [mul_add,coeff_error hu he]; ring

theorem input_bound (hs : Measurable s) (hl : 0 < m+n) (hc : complete ξ K)
    (ht : Measurable u) (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (u ω))
    (ha : amplified ξ K T) (hT : 0 < T) (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1/2) (hv : vacuumFormula m n b)
    (rows : (∫ ω, boundary m n b (K ω * Y) ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*H) :
    (∫ ω, observed m n b (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient b * H + (prefactor b + 6) * ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^b := by
  refine (entropy_transfer hl hc hs ht eq ha hT hy hb hu).trans ?_
  refine (add_le_add_right (proxy_bound hl hc ht eq ha hT hy hb hu hv rows) _).trans_eq ?_
  ring

end Monitoring.Covariance
