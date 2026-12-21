import Monitoring.ProxyMean
import Monitoring.TailBound
import Monitoring.OneLeg

open Matrix MeasureTheory
noncomputable section
namespace Monitoring

variable {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Finset ℕ} {b e H : ℝ} {S : Ω → ℝ}
  {x y : Ω → Rows A → J → ℝ}
  {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

/-- Transfer from the true row bound to the entropy of an arbitrary
    output. G is computed from the projected covariance of the auxiliary
    pure Gaussian state. All averages refer to the original law.
    The identification with the physical instrument, the Schmidt
    inequality and the spectral data are inputs to this theorem. -/
theorem arbitrary_bound (hb : 0 < b) (hb' : b ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1) (size : A.card ≤ Fintype.card ι)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (y ω) (Z ω) * full (X ω) (y ω) (Z ω) =
      full (X ω) (y ω) (Z ω))
    (intS : Integrable S P)
    (intG : Integrable (fun ω => entropy b (herm ω).eigenvalues) P)
    (fin : Integrable (fun ω => ∑ r, radius (x ω r)^exponent b) P)
    (finD : Integrable (fun ω => ∑ r, rowSqDiff x y ω r) P)
    (finE : Integrable (fun ω => ∑ r, (rowSqDiff x y ω r)^b) P)
    (rows : (∫ ω, ∑ r, radius (x ω r)^exponent b ∂P) ≤ 2 * H)
    (dev : (∫ ω, ∑ r, rowSqDiff x y ω r ∂P) ≤ 8*Fintype.card ι*e)
    (data : Occupations ι P b e S (fun ω => entropy b (herm ω).eigenvalues)) :
    (∫ ω, S ω ∂P) ≤
      coefficient b * H + (prefactor b+6)*Fintype.card ι*e^b := by
  have prox := proxy_mean hb hb' he size herm pure intG fin finD finE rows dev
  have extra := tail_bound hb hb' he he' intS intG data
  linarith
end Monitoring
