import BondMultiDevice
import RefineVariable

/-! The edge budgets are pointwise sums before taking interval
averages. The squared norm bound is averaged after summing the
channels, so no sum of uniform operator bounds is substituted. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {P : J → Device ends} {h ν g : ℝ}

namespace Device

omit [DecidableEq I] in
theorem valid (X : Device ends) (u v : ℝ) : Pulse.valid ends (X.channel u v) := by
  cases X with
  | read i γ φ hg => exact hg
  | site i E => exact le_rfl
  | drift e H =>
    refine ⟨H.terms.supported u v,?_,?_⟩
    · rw [EdgeTerms.merge]
      exact mean_hermitian H.hermitian u v
    rw [EdgeTerms.merge]
    exact mean_control H.terms.total_int H.bounded H.int u v
  | noise e H =>
    refine ⟨H.terms.supported u v,?_,?_⟩
    · rw [EdgeTerms.merge]
      exact mean_hermitian H.hermitian u v
    rw [EdgeTerms.merge]
    exact mean_control H.terms.total_int H.bounded H.int u v

theorem integrated_drift (X : Device ends) (e : I) (u v : ℝ) :
    IntervalIntegrable (X.driftRate e) volume u v := by
  cases X with
  | drift i H =>
    by_cases h : i = e
    · rw [show (drift i H).driftRate e = H.b by funext t; simp [driftRate,h]]
      exact H.int u v
    rw [show (drift i H).driftRate e = fun _ => 0 by funext t; simp [driftRate,h]]
    exact intervalIntegrable_const
  | _ => exact intervalIntegrable_const

theorem integrated_noise (X : Device ends) (e : I) (u v : ℝ) :
    IntervalIntegrable (X.noiseRate e) volume u v := by
  cases X with
  | noise i H =>
    by_cases h : i = e
    · rw [show (noise i H).noiseRate e = fun t => H.b t ^ 2 by funext t; simp [noiseRate,h]]
      exact H.sq_int u v
    rw [show (noise i H).noiseRate e = fun _ => 0 by funext t; simp [noiseRate,h]]
    exact intervalIntegrable_const
  | _ => exact intervalIntegrable_const

theorem drift_eq (X : Device ends) (e : I) (u v : ℝ) :
    (X.channel u v).first e = avg (X.driftRate e) u v := by
  cases X with
  | drift i H =>
    by_cases h : i = e <;> simp [Pulse.first,channel,atom,avg,driftRate,h]
  | _ => simp [Pulse.first,channel,atom,avg,driftRate]

theorem noise_le (X : Device ends) (e : I) (u v : ℝ) :
    (X.channel u v).second e ≤ avg (X.noiseRate e) u v := by
  cases X with
  | noise i H =>
    by_cases h : i = e
    · rw [show (noise i H).noiseRate e = fun t => H.b t ^ 2 by funext t; simp [noiseRate,h]]
      simpa [Pulse.second,channel,atom,h] using avg_sq H.int H.sq_int u v
    simp [Pulse.second,channel,atom,h,avg,noiseRate]
  | _ => simp [Pulse.second,channel,atom,avg,noiseRate]

omit [DecidableEq I] in
theorem exposure_eq (X : Device ends) (i : Fin k) (u v : ℝ) :
    (X.channel u v).exposure i = X.readRate i := by
  cases X <;> simp [channel,Pulse.exposure,readRate,atom]

end Device

theorem avg_total_le {f : J → ℝ → ℝ} (hi : ∀ j u v, IntervalIntegrable (f j) volume u v)
    (hh : ∀ t, ∑ j, f j t ≤ h) {u v : ℝ} (hu : u < v) :
    ∑ j, avg (f j) u v ≤ h := by
  have hg (a b : ℝ) : IntervalIntegrable (fun t => ∑ j, f j t) volume a b := by
    convert IntervalIntegrable.sum univ (f:=f) (fun j _ => hi j a b) using 1
    funext t
    rw [Finset.sum_apply]
  rw [← avg_sum univ (fun j _ => hi j)]
  exact (avg_mono hg (fun _ _ => intervalIntegrable_const) hh u v).trans_eq (avg_const h hu.ne)

theorem Bounds.limits (hp : Bounds P h ν g) :
    Limits ends (fun j => (P j).channel) h ν g := by
  refine ⟨fun j u v _ => (P j).valid u v,?_,?_,?_⟩
  · intro u v hu e
    simp only [Device.drift_eq]
    exact avg_total_le (f:=fun j => (P j).driftRate e)
      (fun j => (P j).integrated_drift e) (hp.drift e) hu
  · intro u v hu e
    refine (sum_le_sum (fun j _ => (P j).noise_le e u v)).trans ?_
    exact avg_total_le (f:=fun j => (P j).noiseRate e)
      (fun j => (P j).integrated_noise e) (hp.noise e) hu
  intro u v _ i
  simp only [Device.exposure_eq]
  exact hp.read i

end Monitoring.Bond
