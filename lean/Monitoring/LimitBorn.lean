import Monitoring.LimitLeg

/-! A nonnegative cost on a normalized output need only be continuous
at positive weights. On null records the Born factor suffices. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}
variable {K : Ω → Mat k} {B : ℕ → Ω → Mat k} {T : ℝ}

theorem born_equiv {Z : Ω → Matrix (Occ k) E ℂ} (hz : entrywise Z)
    (f : Ω → ℝ) (L : ℝ) :
    (Integrable f (bornMeasure ξ Z) ∧ (∫ ω, f ω ∂bornMeasure ξ Z) ≤ L) ↔
    (Integrable (fun ω => probabilityWeight (Z ω) * f ω) ξ ∧
      (∫ ω, probabilityWeight (Z ω) * f ω ∂ξ) ≤ L) := by
  have hw := measurable_weight hz
  have hd : ∀ᵐ ω ∂ξ, ENNReal.ofReal (probabilityWeight (Z ω)) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold bornMeasure
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hd,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hd]
  simp only [ENNReal.toReal_ofReal (Monitoring.weight_nn _),smul_eq_mul]

omit [Fintype E] in
theorem output_continuous (X : Matrix (Occ k) E ℂ) :
    Continuous (fun M : RecordRows k => Matrix.of M * X) :=
  lift_continuous.matrix_mul continuous_const

theorem prob_continuous (X : Matrix (Occ k) E ℂ) :
    Continuous (fun M : RecordRows k => probabilityWeight (Matrix.of M * X)) :=
  Complex.continuous_re.comp
    ((output_continuous X).matrix_mul (output_continuous X).matrix_conjTranspose).matrix_trace

theorem converges.born (h : converges ξ B K) (hk : entrywise K)
    (hb : ∀ i, entrywise (B i)) (X : Matrix (Occ k) E ℂ)
    (f : Mat k → ℝ) (hf : ∀ A, 0 ≤ f A)
    (hm : Measurable (fun ω => f (K ω)))
    (hp : ∀ A, 0 < probabilityWeight (A * X) →
      ContinuousAt (fun M : RecordRows k => f (Matrix.of M)) (rowsOf A))
    (ht : 0 ≤ T)
    (bound : ∀ i, Integrable (fun ω => f (B i ω)) (bornMeasure ξ (fun ω => B i ω * X)) ∧
      (∫ ω, f (B i ω) ∂bornMeasure ξ (fun ω => B i ω * X)) ≤ T) :
    Integrable (fun ω => f (K ω)) (bornMeasure ξ (fun ω => K ω * X)) ∧
      (∫ ω, f (K ω) ∂bornMeasure ξ (fun ω => K ω * X)) ≤ T := by
  obtain ⟨r,_,hr⟩ := TendstoInMeasure.exists_seq_tendsto_ae h
  have hi (i : ℕ) := (born_equiv ((hb (r i)).product (constant_entries X)) _ _).mp (bound (r i))
  have hz := hk.product (constant_entries X)
  apply (born_equiv hz _ _).mpr
  have nn (A : Mat k) := mul_nonneg (Monitoring.weight_nn (A * X)) (hf A)
  refine pass_cost (f:=fun i ω => probabilityWeight (B (r i) ω * X) * f (B (r i) ω))
    ht ((measurable_weight hz).mul hm) (fun _ => nn _)
    (fun i => (hi i).1) (fun _ _ => nn _) (fun i => (hi i).2) ?_
  filter_upwards [hr] with ω hw
  rcases (Monitoring.weight_nn (K ω * X)).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall (fun _ => nn _)⟩
  exact ⟨_,(((prob_continuous X).continuousAt.mul (hp (K ω) he)).tendsto.comp hw),
    Eventually.of_forall fun _ => le_rfl⟩

end Monitoring.Approximation
