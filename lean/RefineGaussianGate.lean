import RefineRotate
import RefineGaussianMean

/-! # Exact spectral Wiener, phase and observation gates -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {U : Mat k} {t B : ℝ} {u v : Occ k → ℂ}

theorem gate_complete (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (hc : ∀ i, logCost t (u i) (v i) = 0) :
    Sector.complete white (gate U t u v) := by
  apply rotate_complete (z:=fun x i => sample t (u i) (v i) x) hu hv
  · intro a
    exact (show Continuous (fun x => sample t (u a) (v a) x) by
      unfold sample whiteStep
      fun_prop).measurable
  intro a
  obtain ⟨ha,he⟩ := sample_moment ht (u a) (v a)
  rw [hc,Real.exp_zero] at he
  exact ⟨ha,he⟩

theorem gate_near_sharp (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (hc : ∀ i, logCost t (u i) (v i) = 0)
    (hb : ∀ i, ‖(t:ℂ) * u i ^ 2 / 2 + v i‖ ≤ B) :
    Near white (gate U t u v) (2 * B) := by
  refine Near.of_mean (gate_complete hu hv ht hc) (fun i j => ?_)
  unfold gate
  rw [(rotate_integral (z:=fun x a => sample t (u a) (v a) x) U
    (fun a => sample_integrable ht _ _) i j).2]
  exact rotate_bound_mean hv (fun a =>
    (sample_drift ht (hc a)).trans (mul_le_mul_of_nonneg_left (hb a) (by norm_num))) i j

theorem gate_near (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (hc : ∀ i, logCost t (u i) (v i) = 0)
    (hb : ∀ i, ‖(t:ℂ) * u i ^ 2 / 2 + v i‖ ≤ B) :
    Near white (gate U t u v) (2 * dim k * B) := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (hb ∅)
  have hd : 1 ≤ dim k := by
    unfold dim
    have ha : 1 ≤ Fintype.card (Occ k) := Fintype.card_pos_iff.mpr ⟨∅⟩
    exact_mod_cast ha
  apply (gate_near_sharp hu hv ht hc hb).mono
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hd) hn

/-- Both unitary noise and the arbitrary-phase onsite observation have
this form. Set w to -i for the first and to sqrt γ exp(i φ) for the second. -/
def stochastic (U : Mat k) (t : ℝ) (w : ℂ) (b : Occ k → ℝ) :=
  gate U t (fun i => w * b i) (fun i => reading w (b i) t)

def deterministic (U : Mat k) (t : ℝ) (b : Occ k → ℝ) :=
  gate U t (fun _ => 0) (fun i => -Complex.I * (b i:ℂ) * t)

theorem reading_drift (w : ℂ) (b t : ℝ) :
    (t:ℂ) * (w * b) ^ 2 / 2 + reading w b t =
      -(Complex.normSq w : ℂ) * b ^ 2 * t / 2 := by
  unfold reading
  ring

theorem stochastic_near (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) (w : ℂ) {b : Occ k → ℝ} (hb : ∀ i, |b i| ≤ B) :
    Near white (stochastic U t w b) (‖w‖ ^ 2 * B ^ 2 * t) := by
  rw [show ‖w‖ ^ 2 * B ^ 2 * t = 2 * (‖w‖ ^ 2 * B ^ 2 * t / 2) by ring]
  apply gate_near_sharp hu hv ht (fun i => log_observation w (b i) t)
  intro i
  rw [reading_drift,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_ofNat]
  gcongr
  exact hb i

theorem deterministic_near (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ t) {b : Occ k → ℝ} (hb : ∀ i, |b i| ≤ B) :
    Near white (deterministic U t b) (2 * (B * t)) := by
  unfold deterministic
  refine gate_near_sharp hu hv ht (fun i => ?_) (fun i => ?_)
  · simp [logCost,Complex.re_mul_ofReal]
  · simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,zero_add,
      norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hb i) ht

end Monitoring.Refine
