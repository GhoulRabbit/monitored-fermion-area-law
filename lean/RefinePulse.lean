import RefineMixed

/-!
# Exact scalar laws on a shared Wiener increment

The mixed response at two spectral values has the same mean as the
single response at their difference. The observation phase cancels.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate

def phase (a b t : ℝ) := -Complex.I * (a:ℂ) * b * t

def offset (w : ℂ) (a b t : ℝ) := reading w b t + phase a b t

def response (w : ℂ) (a b t x : ℝ) := sample t (w*b) (offset w a b t) x

def spectral (U : Mat k) (t : ℝ) (w : ℂ) (a : ℝ) (b : Occ k → ℝ) :=
  gate U t (fun i => w*b i) (fun i => offset w a (b i) t)

theorem offset_cost (w : ℂ) (a b t : ℝ) : logCost t (w*b) (offset w a b t) = 0 := by
  have hp : (phase a b t).re = 0 := by simp [phase,Complex.re_mul_ofReal]
  simpa only [logCost,offset,Complex.add_re,hp,add_zero] using log_observation w b t

theorem offset_drift (w : ℂ) (a b t : ℝ) :
    (t:ℂ) * (w * b) ^ 2 / 2 + offset w a b t =
      -(Complex.normSq w : ℂ) * b ^ 2 * t / 2 + phase a b t := by
  rw [offset,← add_assoc,reading_drift]

theorem response_mixed (w : ℂ) (a b c x t : ℝ) :
    star (response w a b t x) * response w a c t x =
      sample t (conj (w * b) + w * c) (conj (offset w a b t) + offset w a c t) x := by
  simp only [response,sample,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
    map_add,map_mul,Complex.conj_ofReal]
  congr 1
  ring

theorem mixed_exponent (w : ℂ) (a b c t : ℝ) :
    (t:ℂ) * (conj (w * b) + w * c)^2 / 2 + (conj (offset w a b t) + offset w a c t) =
      (t:ℂ) * (w * ((c-b:ℝ):ℂ)) ^ 2 / 2 + offset w a (c-b) t := by
  simp only [offset,reading,phase,map_add,map_mul,map_neg,map_div₀,map_pow,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem mixed_mean {t : ℝ} (ht : 0 ≤ t) (w : ℂ) (a b c : ℝ) :
    Integrable (fun x => star (response w a b t x) * response w a c t x) white ∧
    (∫ x, star (response w a b t x) * response w a c t x ∂white) =
      ∫ x, response w a (c-b) t x ∂white := by
  simp_rw [response_mixed]
  refine ⟨sample_integrable ht _ _,?_⟩
  unfold response
  rw [sample_mean ht,sample_mean ht,mixed_exponent]

def rate (w : ℂ) (a B : ℝ) := ‖w‖ ^ 2 * B + 2 * |a|

theorem drift_bound {t : ℝ} (ht : 0 ≤ t) (w : ℂ) (a b : ℝ) :
    2 * ‖(t:ℂ) * (w*b)^2 / 2 + offset w a b t‖ ≤ rate w a |b| * |b| * t := by
  rw [offset_drift]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [phase,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq,norm_pow,abs_of_nonneg ht,abs_norm,rate]
  apply le_of_eq
  ring

theorem drift_mean {t B : ℝ} (ht : 0 ≤ t) (w : ℂ) (a b : ℝ) (hb : |b| ≤ B) :
    ‖(∫ x, response w a b t x ∂white) - 1‖ ≤ rate w a B * |b| * t := by
  apply ((sample_drift ht (offset_cost w a b t)).trans (drift_bound ht w a b)).trans
  unfold rate
  gcongr

theorem spectral_complete {U : Mat k} {t : ℝ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (w : ℂ) (a : ℝ) (b : Occ k → ℝ) :
    Sector.complete white (spectral U t w a b) :=
  gate_complete hu hv ht (fun i => offset_cost w a (b i) t)

theorem spectral_near {U : Mat k} {t B : ℝ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (w : ℂ) (a : ℝ) {b : Occ k → ℝ} (hb : ∀ i, |b i| ≤ B) :
    Near white (spectral U t w a b) (rate w a B * B * t) := by
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb ∅)
  refine Near.of_mean (spectral_complete hu hv ht w a b) (fun i j => ?_)
  unfold spectral gate
  rw [(rotate_integral (z:=fun x l => sample t (w * b l) (offset w a (b l) t) x) U
    (fun _ => sample_integrable ht _ _) i j).2]
  refine rotate_bound_mean hv (fun l => (drift_mean ht w a _ (hb l)).trans ?_) i j
  unfold rate
  gcongr
  exact hb l

end Monitoring.Refine
