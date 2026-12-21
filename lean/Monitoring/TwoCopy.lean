import Monitoring.BoostLoss
import Monitoring.ProxyMean
import Monitoring.Swap

open Real MeasureTheory Finset Matrix
noncomputable section
namespace Monitoring

variable {Ω J ι m : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype ι]
    [DecidableEq ι] [Fintype m] {ξ P : Measure Ω} [IsProbabilityMeasure P]
    {A : Finset ℕ} {b r H c : ℝ} {S : Ω → ℝ}
    {x y : Ω → Rows A → J → ℝ}
    {X : Ω → Matrix (Rows A) (Rows A) ℂ} {Z : Ω → Matrix J J ℂ}

/-- Fixed-word tests and two distinct measures. The input required
    below is the word-by-word real-transport bound. The comparison
    with the annihilation test is a pointwise assumption. -/
structure Tests (m ι : Type*) [Fintype m] [Fintype ι] [DecidableEq ι]
    (ξ P : Measure Ω) (p : Ω → Finset ι → ℝ) (r c : ℝ) where
  Y : Ω → Finset m → ℝ
  d : Ω → ℝ
  size : Fintype.card m = 2*Fintype.card ι
  nonneg : ∀ᵐ ω ∂ξ, ∀ I, 0 ≤ Y ω I
  fin : ∀ I, Integrable (fun ω => Y ω I) ξ
  upper : ∀ I, (∫ ω, Y ω I ∂ξ) ≤ exp (2*Fintype.card ι*r^3)
  test : ∀ᵐ ω ∂ξ, ∀ J, d ω * contained (p ω) J * c^J.card ≤
    ∑ I : Finset m with I.card = J.card, Y ω I
  weighted : Integrable (fun ω => d ω * tilted (p ω) (1+r⁻¹)) ξ
  born : (∫ ω, tilted (p ω) (1+r⁻¹) ∂P) = ∫ ω, d ω * tilted (p ω) (1+r⁻¹) ∂ξ

/-- Arbitrary input, including the small-order tail. The covariance
    of the auxiliary pure state is represented by the projection full.
    S can be the entropy at any order at least b. The paper supplies
    the physical identification, deviation estimate and Schmidt bound. -/
theorem two_copy_bound (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c) (scale : 1/2 ≤ c*r^3)
    (size : A.card ≤ Fintype.card ι)
    (herm : ∀ ω, (X ω).IsHermitian)
    (pure : ∀ᵐ ω ∂P, full (X ω) (y ω) (Z ω) * full (X ω) (y ω) (Z ω) =
      full (X ω) (y ω) (Z ω))
    (intS : Integrable S P)
    (intG : Integrable (fun ω => entropy b (herm ω).eigenvalues) P)
    (fin : Integrable (fun ω => ∑ i, radius (x ω i)^exponent b) P)
    (finD : Integrable (fun ω => ∑ i, rowSqDiff x y ω i) P)
    (finE : Integrable (fun ω => ∑ i, (rowSqDiff x y ω i)^b) P)
    (rows : (∫ ω, ∑ i, radius (x ω i)^exponent b ∂P) ≤ 2 * H)
    (p : Ω → Finset ι → ℝ) (hp : ∀ᵐ ω ∂P, ∀ B, 0 ≤ p ω B)
    (unit : ∀ᵐ ω ∂P, ∑ B, p ω B = 1)
    (positive : ∀ᵐ ω ∂P, 0 < loss b (p ω))
    (finT : Integrable (fun ω => tilted (p ω) (1+r⁻¹)) P)
    (finL : Integrable (fun ω => log (tilted (p ω) (1+r⁻¹))) P)
    (fN : Integrable (fun ω => excitations (p ω)) P)
    (dev : ∀ᵐ ω ∂P, ∑ i, rowSqDiff x y ω i ≤ 8*excitations (p ω))
    (schmidt : ∀ᵐ ω ∂P, S ω ≤ entropy b (herm ω).eigenvalues +
                  log (loss b (p ω))/(1-b))
    (D : Tests m ι ξ P p r c) :
    (∫ ω, S ω ∂P) ≤ coefficient b * H +
      ((9:ℝ)^b*prefactor b+8)*Fintype.card ι*r^b := by
  have moment := occupation_moment rfl D.size hr hr' hc scale D.Y D.d p D.nonneg
    D.fin D.upper D.test D.weighted D.born
  have n := excitation_mean hr hr' p hp unit finT finL fN moment
  have e : (∫ ω, ∑ i, rowSqDiff x y ω i ∂P) ≤ 8*Fintype.card ι*(9*r) := by
    apply (integral_mono_ae finD (fN.const_mul _) dev).trans
    rw [integral_const_mul]
    linarith
  have g := proxy_mean hb hb' (by positivity : 0 < 9*r) size herm pure intG fin finD finE rows e
  rw [mul_rpow (show (0:ℝ) ≤ 9 by norm_num) hr.le] at g
  have extra := mean_excess hb hb' hr hr' S _ intS intG p hp unit positive finT finL moment schmidt
  linarith

end Monitoring
