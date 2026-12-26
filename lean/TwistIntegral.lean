import TwistPolynomial
import SectorMeasure

noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory
variable {k : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J] [Fintype J]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) J ℂ} {l : List (Fin k)} {θ a b C : ℝ}

def fixedBound (ξ : Measure Ω) (K : Ω → Mat k) (X : Matrix (Occ k) J ℂ)
    (l : List (Fin k)) (θ C : ℝ) :=
  ∀ I, Integrable (fun ω => wordCost (K ω) X l θ I) ξ ∧
    (∫ ω, wordCost (K ω) X l θ I ∂ξ) ≤ C

theorem total_integral (hp : fixedBound ξ K X l θ C) (hn : fixedBound ξ K X l (-θ) C)
    (ha : 0 ≤ a) :
    Integrable (fun ω => totalCost (K ω) X l θ a) ξ ∧
    (∫ ω, totalCost (K ω) X l θ a ∂ξ) ≤ (1+a)^(2*k) * C := by
  have hi (I : Index k) : Integrable (fun ω => a^I.card * meanCost (K ω) X l θ I) ξ :=
    (((hp I).1.add (hn I).1).div_const 2).const_mul _
  unfold totalCost
  refine ⟨integrable_finset_sum _ fun I _ => hi I, ?_⟩
  have h : (∑ I : Index k, a^I.card) = (1+a)^(2*k) := by
    simpa [Mode, Nat.mul_comm] using all_poly (Mode k) a
  rw [integral_finset_sum _ fun I _ => hi I, ← h, Finset.sum_mul]
  refine sum_le_sum fun I _ => ?_
  unfold meanCost
  rw [integral_const_mul, integral_div, integral_add (hp I).1 (hn I).1]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  linarith [(hp I).2, (hn I).2]

def gen (U : Oriented k) (Y : Matrix (Occ k) J ℂ) (x : ℝ) :=
  ∑ B : Occ k, (1+x)^B.card * probabilities U (Clip.normalize Y) B

theorem gen_integral (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hl : l.Nodup) (hu : l.toFinset = univ)
    (hp : fixedBound ξ K X l θ C) (hn : fixedBound ξ K X l (-θ) C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let x := b*a*Real.sqrt (Real.cosh (4*θ))
    let P := bornMeasure ξ (fun ω => K ω * X)
    Integrable (fun ω => gen (t ω).1 (K ω * X) x) P ∧
    (∫ ω, gen (t ω).1 (K ω * X) x ∂P) ≤ (1+b)^k * ((1+a)^(2*k) * C) := by
  intro x P
  have hy := hk.product (constant_entries X)
  have hz : entrywise (fun ω => Clip.normalize (K ω * X)) := by
    intro i j
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_weight hy).sqrt.inv).mul (hy i j)
  have hm := (matrix_entries ht.fst).adjoint.product hz
  have hf : Measurable (fun ω => gen (t ω).1 (K ω * X) x) :=
    Finset.measurable_sum _ fun B _ => (Finset.measurable_sum _ fun j _ =>
      (hm B j).norm.pow_const 2).const_mul ((1+x)^B.card)
  have h0 (ω : Ω) : 0 ≤ gen (t ω).1 (K ω * X) x := by
    unfold gen probabilities
    dsimp [x]
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hv := total_integral hp hn ha
  have h := under_born hy hf h0 (hv.1.const_mul ((1+b)^k))
    (eq.mono fun _ he => generating_bound he X hl hu θ ha hb)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv.2 (by positivity)

end Monitoring.Twist
