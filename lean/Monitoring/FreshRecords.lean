import Monitoring.PairedRates
import Monitoring.RecordSpectator
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrated prices with arbitrary spectators and fresh records. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory
open scoped Kronecker
variable {D J F L W Ω Λ : Type*} [Fintype D] [Fintype J] [Fintype F] [Fintype L] [Fintype W]
  [DecidableEq D] [DecidableEq F] [DecidableEq W]
  [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ} {a b : ℝ}

def recordPrice (ξ : Measure Ω) (M : Ω → Matrix D J ℂ) (b : ℝ) : Prop :=
  entrywise M ∧ Integrable (fun ω => schmidtSum (M ω)) ξ ∧ (∫ ω, schmidtSum (M ω) ∂ξ) ≤ b

theorem record_pair_price {A : Ω → Matrix F D ℂ} {B : Ω → Matrix F J ℂ}
    (hA : vectorBound ξ A a) (hB : vectorBound ξ B b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (M : Matrix (D × W) (J × W) ℂ) :
    recordPrice ξ (fun ω => (A ω ⊗ₖ (1 : Matrix W W ℂ)) * M *
      (B ω ⊗ₖ (1 : Matrix W W ℂ))ᴴ) (Real.sqrt (a*b) * schmidtSum M) := by
  have hK := (hA.spectator (J:=W)).recorded
  have hL := (hB.spectator (J:=W)).recorded
  exact ⟨(hK.1.product (constant_entries M)).product hL.1.adjoint,recorded_rates hK hL ha hb M⟩

variable [SFinite η] [SFinite ξ]

theorem integrated_fresh {f : Ω × Λ → ℝ} {g : Ω → ℝ} (hf : Measurable f)
    (hn : ∀ p, 0 ≤ f p) (hg : Integrable g ξ)
    (h : ∀ x, Integrable (fun y => f (x,y)) η ∧ (∫ y, f (x,y) ∂η) ≤ g x) :
    Integrable f (ξ.prod η) ∧ (∫ p, f p ∂ξ.prod η) ≤ (∫ x, g x ∂ξ) := by
  have em : Integrable (fun x => ∫ y, f (x,y) ∂η) ξ := by
    apply hg.mono' (hf.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hn (x,y))]
    exact (h x).2
  have hi : Integrable f (ξ.prod η) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => (h x).1,?_⟩
    simpa only [Real.norm_of_nonneg (hn _)] using em
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact integral_mono em hg fun x => (h x).2

theorem recordPrice.step {M : Ω → Matrix D J ℂ} {N : Ω × Λ → Matrix F L ℂ}
    (h : recordPrice ξ M b) (ha : 0 ≤ a) (hm : entrywise N)
    (hN : ∀ x, recordPrice η (fun y => N (x,y)) (a * schmidtSum (M x))) :
    recordPrice (ξ.prod η) N (a*b) := by
  obtain ⟨hi,hj⟩ := integrated_fresh (η:=η) (measurable_schmidt hm)
    (fun _ => schmidt_nonneg _) (h.2.1.const_mul a) (fun x => (hN x).2)
  rw [integral_const_mul] at hj
  exact ⟨hm,hi,hj.trans (mul_le_mul_of_nonneg_left h.2.2 ha)⟩

omit [Fintype D] [Fintype J] [DecidableEq D] in
theorem entrywise.precompose {M : Ω → Matrix D J ℂ} {f : Λ → Ω}
    (hM : entrywise M) (hf : Measurable f) : entrywise (fun x => M (f x)) :=
  fun i j => (hM i j).comp hf

omit [DecidableEq D] [DecidableEq F] in
theorem entrywise.measurable_square {K : Ω → Matrix F D ℂ} (hk : entrywise K) (v : D → ℂ) :
    Measurable (fun ω => squareMass (K ω *ᵥ v)) := by
  apply Finset.measurable_sum
  intro i _
  apply Complex.continuous_normSq.measurable.comp
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hk i j).mul measurable_const

omit [DecidableEq D] [DecidableEq F] in
theorem vectorBound.fresh {K : Ω → Matrix D J ℂ} {L' : Λ → Matrix F D ℂ}
    (hK : vectorBound ξ K a) (hL : vectorBound η L' b) (hb : 0 ≤ b) :
    vectorBound (ξ.prod η) (fun p => L' p.2 * K p.1) (b*a) := by
  have hm := (hL.1.precompose (measurable_snd (α:=Ω))).product
    (hK.1.precompose (measurable_fst (β:=Λ)))
  refine ⟨hm,?_⟩
  intro v
  obtain ⟨hi,hj⟩ := hK.2 v
  have h (x : Ω) : Integrable (fun y => squareMass ((L' y * K x) *ᵥ v)) η ∧
      (∫ y, squareMass ((L' y * K x) *ᵥ v) ∂η) ≤ b * squareMass (K x *ᵥ v) := by
    simpa only [mulVec_mulVec] using hL.2 (K x *ᵥ v)
  obtain ⟨hp,hq⟩ := integrated_fresh (hm.measurable_square v)
    (fun _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (hi.const_mul b) h
  rw [integral_const_mul] at hq
  exact ⟨hp,hq.trans ((mul_le_mul_of_nonneg_left hj hb).trans_eq (mul_assoc _ _ _).symm)⟩

end Monitoring
