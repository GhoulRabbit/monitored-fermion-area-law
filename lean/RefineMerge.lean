import RefineAtom

/-!
# Exact aggregation on a single channel

The argument of rawPulse is the actual Wiener increment on an interval.
Subintervals may have unequal widths. The formula includes singular
covariance, deterministic phases and the observation at arbitrary angle.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

def rawPulse (U : Mat k) (b : Occ k → ℝ) (w : ℂ) (a t z : ℝ) : Mat k :=
  Bond.rotate U fun i => Complex.exp (w * b i * z + offset w a (b i) t)

theorem raw_zero {U : Mat k} (hv : U * Uᴴ = 1) (b : Occ k → ℝ) (w : ℂ) (a : ℝ) :
    rawPulse U b w a 0 0 = 1 := by
  simp only [rawPulse,offset,reading,phase,Complex.ofReal_zero,mul_zero,zero_div,
    add_zero,Complex.exp_zero,Bond.rotate,diagonal_one,Matrix.mul_one,hv]

theorem raw_sample (U : Mat k) (b : Occ k → ℝ) (w : ℂ) (a t x : ℝ) :
    spectral U t w a b x = rawPulse U b w a t (whiteStep t x) := rfl

theorem raw_merge {U : Mat k} (hu : Uᴴ * U = 1) (b : Occ k → ℝ) (w : ℂ)
    (a t z u v : ℝ) :
    rawPulse U b w a t z * rawPulse U b w a u v =
      rawPulse U b w a (t+u) (z+v) := by
  unfold rawPulse
  rw [rotate_mul hu]
  apply congrArg (Bond.rotate U)
  funext i
  rw [← Complex.exp_add]
  congr 1
  simp only [offset,phase,reading,Complex.ofReal_add]
  ring

def normalize (t z : ℝ) := z / Real.sqrt (2*t)

theorem step_normalize {t : ℝ} (ht : 0 < t) (z : ℝ) :
    whiteStep t (normalize t z) = z := by
  have hp : Real.sqrt (2*t) ≠ 0 := by positivity
  exact mul_div_cancel₀ z hp

variable {I : Type*} {U : Mat k} {b : Occ k → ℝ} {w : ℂ} {a : ℝ}

omit [MeasurableSpace Ω] in
theorem word_merge (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    {D : I → Ω → Mat k} {y : Ω} {l : List I} {t z : I → ℝ}
    (h : ∀ i ∈ l, D i y = rawPulse U b w a (t i) (z i)) :
    word D l y = rawPulse U b w a (cost t l) (cost z l) := by
  induction l with
  | nil => exact (raw_zero hv b w a).symm
  | cons i l ih =>
    change D i y * word D l y =
      rawPulse U b w a (t i + cost t l) (z i + cost z l)
    rw [h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem i hj)),raw_merge hu]

end Monitoring.Refine
