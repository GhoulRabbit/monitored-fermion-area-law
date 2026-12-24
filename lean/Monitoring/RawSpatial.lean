import Monitoring.RawMean
import Monitoring.RawBook
import Monitoring.Records

/-! Local histories at a site imply a powered row bound under the Born law.
All compatible terms share the same exploration budget. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}

variable {F : Type*} [Fintype F] {z q : ℝ}
    {Z : Ω → Matrix (Occ (m+n)) E ℂ}

def spatial (C F : Type*) [Fintype F] (ξ : Measure Ω)
    (Z : Ω → Matrix (Occ (m+n)) E ℂ) (z q T : ℝ) (i : Mode m) : Prop :=
  ∃ A : Family C F (Occ (m+n)) ξ z q 1, rowExpansion ξ Z i A.terms A.output ∧
    ∀ c ∈ A.terms, m - i.1.val ≤ A.bonds c ∨ q ^ A.visits c ≤ T

variable [Inhabited F]

theorem spatial.mean (ht : 0 ≤ T) (h : Discounts z q) (hz : entrywise Z)
    {i : Mode m} (ha : spatial C F ξ Z z q T i) :
    Integrable (fun ω => radius (across m n (Z ω) i)) (bornMeasure ξ Z) ∧
    (∫ ω, radius (across m n (Z ω) i) ∂bornMeasure ξ Z) ≤
      max (z ^ (m - i.1.val)) T := by
  obtain ⟨A,he,hc⟩ := ha
  have hs := mean_row hz he A.finite
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hlow : 0 ≤ max (z ^ (m - i.1.val)) T := le_max_of_le_right ht
  apply le_trans (A.cap h zero_le_one hlow ?_) (mul_one _).le
  intro c hmem
  exact (hc c hmem).imp
    (fun d => le_max_of_le_left (pow_le_pow_of_le_one h.z0 h.z1 d))
    (fun d => le_max_of_le_right d)

def rowEstimate (ξ : Measure Ω) (Z : Ω → Matrix (Occ (m+n)) E ℂ) (z T : ℝ)
    (i : Mode m) : Prop :=
  Integrable (fun ω => radius (across m n (Z ω) i)) (bornMeasure ξ Z) ∧
    (∫ ω, radius (across m n (Z ω) i) ∂bornMeasure ξ Z) ≤
      max (z ^ (m - i.1.val)) T

theorem rowEstimate.power [IsProbabilityMeasure (bornMeasure ξ Z)]
    (hz0 : 0 ≤ z) (hz : entrywise Z)
    {i : Mode m} (hs : rowEstimate ξ Z z T i) (hb : 0 < b) :
    (∫ ω, radius (across m n (Z ω) i)^exponent b ∂bornMeasure ξ Z) ≤
      max ((z ^ exponent b) ^ (m - i.1.val)) (T ^ exponent b) := by
  have hd := exponent_mem hb
  refine (average_power hd.1.le hd.2 (Filter.Eventually.of_forall fun _ => radius_nonneg _)
    hs.1 (row_int hz i hd.1.le) hs.2).trans ?_
  have he : (z ^ (m - i.1.val)) ^ exponent b = (z ^ exponent b) ^ (m - i.1.val) := by
    rw [← Real.rpow_natCast_mul hz0, mul_comm _ (exponent b), Real.rpow_mul_natCast hz0]
  rcases le_total (z ^ (m - i.1.val)) T with d|d
  · rw [max_eq_right d]
    exact le_max_right _ _
  rw [max_eq_left d,he]
  exact le_max_left _ _


end Monitoring.Components
