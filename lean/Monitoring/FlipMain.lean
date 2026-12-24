import Monitoring.FlipLaw
import Monitoring.FlipEntropy

/-! Low-order comparison for the one-leg hypothesis, with no auxiliary
integrability or Born normalization assumptions. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b T : ℝ}

theorem first_moment (hc : complete ξ K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω : ℂ) • normal chainMajorana (t ω))
    (ha : amplified ξ K T) (hx : probabilityWeight X = 1) :
    (∫ ω, max (excitations (t ω).1 (K ω * X)) (∑ i, ratios (t ω) i)
      ∂bornMeasure ξ (fun ω => K ω * X)) ≤
        (k:ℝ) * min 1 (Real.sqrt (2*k) * T) := by
  letI := hc.probability hx
  exact (one_leg_transfer hc.1 ht eq ha hx).2

variable {A : Ω → Mat (m+n)} {Y : Matrix (Occ (m+n)) E ℂ} {u : Ω → Data (m+n)}

theorem entropy_transfer (hl : 0 < m+n) (hc : complete ξ A)
    (hs : Measurable s) (ht : Measurable u)
    (eq : ∀ᵐ ω ∂ξ, A ω = (s ω : ℂ) • normal chainMajorana (u ω))
    (ha : amplified ξ A T) (hT : 0 < T) (hy : probabilityWeight Y = 1)
    (hb : 0 < b) (hu : b ≤ 1/2) :
    (∫ ω, observed m n b (A ω) Y ∂bornMeasure ξ (fun ω => A ω * Y)) ≤
      (∫ ω, vacuum m n b (u ω) ∂bornMeasure ξ (fun ω => A ω * Y)) +
        6 * ((m+n:ℕ):ℝ) * (price (m+n) T)^b := by
  letI := hc.probability hy
  have he : 0 < price (m+n) T := by
    have h : 0 < ((m+n:ℕ):ℝ) := by exact_mod_cast hl
    exact lt_min one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos h)) hT)
  refine entropy_of_ratio hc.bound hs ht eq hy hb hu he (min_le_left _ _)
    (physical_ratios hc.1 ht eq ha hy) ?_ ?_
  · apply entropy_integrable hb hu
    intro i j
    exact (hc.1.product (constant_entries Y)) (merge m n (i,j.1)) j.2
  · simp_rw [slab_entropy]
    apply entropy_integrable hb hu
    intro i j
    exact matrix_entries ht.fst (merge m n (i,j)) ∅

theorem uniform_frame (hl : 0 < m+n) (hc : complete ξ A)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (A ω) ∈ closure (admits chainMajorana))
    (ha : amplified ξ A T) (hT : 0 < T) :
    ∃ u : Ω → Data (m+n), Measurable u ∧
      (∀ᵐ ω ∂ξ, A ω = (scale (rowsOf (A ω)):ℂ) • normal chainMajorana (u ω)) ∧
      ∀ (Y : Matrix (Occ (m+n)) E ℂ), probabilityWeight Y = 1 →
        ∀ b : ℝ, 0 < b → b ≤ 1/2 →
          (∫ ω, observed m n b (A ω) Y ∂bornMeasure ξ (fun ω => A ω * Y)) ≤
            (∫ ω, vacuum m n b (u ω) ∂bornMeasure ξ (fun ω => A ω * Y)) +
              6 * ((m+n:ℕ):ℝ) * (price (m+n) T)^b := by
  obtain ⟨hs,u,ht,eq⟩ := measurable_majorana_form hc.1 hn
  exact ⟨u,ht,eq,fun _ hy _ hb hu => entropy_transfer hl hc hs ht eq ha hT hy hb hu⟩

end Monitoring.Sector
