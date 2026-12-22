import Monitoring.Flag
import Monitoring.RenyiBound
import Monitoring.Swap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! From the two-copy coefficient matrix to an exponential moment under the Born law. -/
noncomputable section
namespace Monitoring
open MeasureTheory Real Finset
open scoped ENNReal

variable {k : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
  {a : ℝ} {ξ : Measure Ω}

def trajectoryEntropy (a : ℝ) (M : Matrix (Occ k) J ℂ) :=
  spectralRenyi a (fun i => coefficients M i / probabilityWeight M)

def bornMeasure (ξ : Measure Ω) (M : Ω → Matrix (Occ k) J ℂ) :=
  ξ.withDensity (fun ω => ENNReal.ofReal (probabilityWeight (M ω)))

variable [DecidableEq J]

theorem renyi_swap (ha : 1/2 ≤ a) (M : Matrix (Occ k) J ℂ) :
    probabilityWeight M * exp (trajectoryEntropy a M) ≤ swapCost M := by
  apply le_trans _ (arbitrary_swap_value M)
  by_cases h : probabilityWeight M = 0
  · simp [h]
  have hsum : ∑ i, coefficients M i / probabilityWeight M = 1 := by
    rw [← sum_div,← weight_sum,div_self h]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (renyi_le_half (fun i => div_nonneg (coefficients_nn M i) (weight_nn M)) hsum ha))
    (weight_nn M)

theorem swap_integral (ha : 1/2 ≤ a) {M : Ω → Matrix (Occ k) J ℂ}
    (hm : Measurable (fun ω => probabilityWeight (M ω)))
    (hs : Measurable (fun ω => trajectoryEntropy a (M ω)))
    (hz : Integrable (fun ω => swapCost (M ω)) ξ) :
    Integrable (fun ω => exp (trajectoryEntropy a (M ω))) (bornMeasure ξ M) ∧
    (∫ ω, exp (trajectoryEntropy a (M ω)) ∂bornMeasure ξ M) ≤ ∫ ω, swapCost (M ω) ∂ξ := by
  have hf : ∀ᵐ ω ∂ξ, ENNReal.ofReal (probabilityWeight (M ω)) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun ω => probabilityWeight (M ω) * exp (trajectoryEntropy a (M ω))) ξ := by
    apply hz.mono' (hm.mul hs.exp).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nn _) (exp_pos _).le)]
    exact renyi_swap ha _
  unfold bornMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hf,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hf]
  simp only [ENNReal.toReal_ofReal (weight_nn _),smul_eq_mul]
  exact ⟨hi, integral_mono hi hz (fun ω => renyi_swap ha (M ω))⟩

variable {C H E : Type*} [Fintype H] [Inhabited H] [DecidableEq E]
  {s : Finset C} {A : Finset ℕ} {cut : Finset E} {v : C → ℝ} {T q x : ℝ}

theorem trajectory_moment (ha : 1/2 ≤ a) {N : Ω → Matrix (Occ A.card) J ℂ}
    (hm : Measurable (fun ω => probabilityWeight (N ω)))
    (hs : Measurable (fun ω => trajectoryEntropy a (N ω)))
    (D : Marks s (fun c => 2*v c) ξ (fun ω => swapCost (N ω)))
    (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hx' : x < 1)
    (nonneg : ∀ c ∈ s, 0 ≤ v c)
    (initial : C → Prop) [DecidablePred initial]
    (src : C → ℕ) (edge : C → E) (layer : C → ℕ) (M : ℕ)
    (hit : ∀ c ∈ s.filter initial, src c ∈ A)
    (timed : ∀ i ∈ A, Rooted H ((s.filter initial).filter (fun c => src c = i)) v T)
    (cross : ∀ c ∈ s.filter (fun c => ¬initial c), edge c ∈ cut)
    (when : ∀ c ∈ s.filter (fun c => ¬initial c), layer c < M)
    (restart : ∀ e ∈ cut, ∀ k ∈ range M, Rooted H
      (((s.filter (fun c => ¬initial c)).filter (fun c => edge c = e)).filter
        (fun c => layer c = k)) v ((2/q*(x/(1-x)))*q^(k+1))) :
    Integrable (fun ω => exp (trajectoryEntropy a (N ω))) (bornMeasure ξ N) ∧
    (∫ ω, exp (trajectoryEntropy a (N ω)) ∂bornMeasure ξ N) ≤
    exp (2*cut.card*boundaryPrice q x + 2*A.card*T) := by
  obtain ⟨hi,he⟩ := swap_integral ha hm hs D.fin
  exact ⟨hi,swap_moment (S:=fun ω => trajectoryEntropy a (N ω)) D hq hq' hx hx' nonneg
    initial src edge layer M hit timed cross when restart he⟩

end Monitoring
