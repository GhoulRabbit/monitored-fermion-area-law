import BondMultiPoisson
import Mathlib.Probability.ProductMeasure

/-! Exact finite-time Poisson histories, including intensity zero.
Conditional on the number of rings, their unsorted times are
independent uniforms. The unused uniform sequence keeps the sample
space independent of the count. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Classical

def ringMass (l : ℝ≥0) (j : ℕ) := Real.exp (-l) * ((l:ℝ)^j / (j.factorial:ℝ))

theorem ringMass_nonneg (l : ℝ≥0) (j : ℕ) : 0 ≤ ringMass l j := by
  unfold ringMass
  positivity

theorem ringMass_sum (l : ℝ≥0) : HasSum (ringMass l) 1 := by
  have he : HasSum (fun j : ℕ => (l:ℝ)^j / (j.factorial:ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  simpa only [ringMass,← Real.exp_add,neg_add_cancel,Real.exp_zero] using
    he.mul_left (Real.exp (-(l:ℝ)))

def ringCount (l : ℝ≥0) : Measure ℕ :=
  Measure.sum fun j => ENNReal.ofReal (ringMass l j) • Measure.dirac j

instance ringCount_probability (l : ℝ≥0) : IsProbabilityMeasure (ringCount l) := by
  constructor
  simp only [ringCount,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (ringMass_nonneg l) (ringMass_sum l).summable,
    (ringMass_sum l).tsum_eq,ENNReal.ofReal_one]

theorem ringCount_singleton (l : ℝ≥0) (j : ℕ) :
    ringCount l {j} = ENNReal.ofReal (ringMass l j) := by
  rw [ringCount,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single j]
  · simp
  intro m hm
  simp [Measure.dirac_apply,hm]

def clockUniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance clockUniform_probability : IsProbabilityMeasure clockUniform := by
  constructor
  simp [clockUniform,Real.volume_Ioo]

abbrev OneClock := ℕ × (ℕ → ℝ)

def clockLaw (l : ℝ≥0) : Measure OneClock :=
  (ringCount l).prod (Measure.infinitePi fun _ : ℕ => clockUniform)

instance clockLaw_probability (l : ℝ≥0) : IsProbabilityMeasure (clockLaw l) := by
  unfold clockLaw
  infer_instance

def silent : Set OneClock := {z | z.1 = 0}

theorem silent_measurable : MeasurableSet silent := measurable_fst (measurableSet_singleton 0)

theorem silent_probability (l : ℝ≥0) : (clockLaw l).real silent = Real.exp (-l) := by
  have he : silent = ({0} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℝ)) := by ext; simp [silent]
  rw [measureReal_def,he,clockLaw,Measure.prod_prod,measure_univ,mul_one,
    ringCount_singleton,ENNReal.toReal_ofReal (ringMass_nonneg ..)]
  simp [ringMass]

abbrev Clock (k : ℕ) := Fin k → OneClock

def allClocks (k : ℕ) (l : ℝ≥0) : Measure (Clock k) := Measure.pi fun _ => clockLaw l

instance allClocks_probability (k : ℕ) (l : ℝ≥0) : IsProbabilityMeasure (allClocks k l) := by
  unfold allClocks
  infer_instance

def number {k : ℕ} (z : Clock k) := ∑ i, (z i).1

theorem number_measurable (k : ℕ) : Measurable (@number k) := by
  unfold number
  fun_prop

def sitesHit {k : ℕ} (z : Clock k) := ringing (fun _ => silent) z

theorem hit_set {k : ℕ} (z : Clock k) (i : Fin k) : i ∈ sitesHit z ↔ 0 < (z i).1 := by
  simp [sitesHit,ringing,silent,Nat.pos_iff_ne_zero]

theorem clock_probability {k : ℕ} (l : ℝ≥0) (S : Occ k) :
    MeasurableSet (absent sitesHit S) ∧
    (allClocks k l).real (absent sitesHit S) = Real.exp (-(S.card*(l:ℝ))) :=
  independent_absence (fun _ => silent_measurable) (fun _ => silent_probability l) S

end Monitoring.Bond
