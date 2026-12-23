import Monitoring.MomentTrace
import Monitoring.MomentContinuous

/-! Entropy on trajectory space, including vanishing Born weights. -/
noncomputable section
namespace Monitoring
open Matrix Finset MeasureTheory
open scoped Kronecker

variable {D J Ω : Type*} [Fintype D] [Fintype J] [MeasurableSpace Ω]

theorem normalized_mem_unit [DecidableEq D] (M : Matrix D J ℂ) (i : D) :
    coefficients M i / probabilityWeight M ∈ Set.Icc (0 : ℝ) 1 := by
  have hw := weight_nn M
  refine ⟨div_nonneg (coefficients_nn M i) hw,?_⟩
  rcases hw.eq_or_lt with eq|pos
  · rw [← eq,div_zero]
    exact zero_le_one
  rw [div_le_iff₀ pos, one_mul, weight_sum]
  exact single_le_sum (fun j _ => coefficients_nn M j) (mem_univ i)

theorem entrywise.entropy {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {M : Ω → Matrix (Occ k) J ℂ} (hm : entrywise M) :
    Measurable (fun ω => trajectoryEntropy a (M ω)) :=
  measurable_spectral_renyi (x := fun ω i => coefficients (M ω) i / probabilityWeight (M ω))
    (fun ω => normalized_mem_unit (M ω)) (measurable_moment hm) ha

variable {k : ℕ} {C H : Type*} [DecidableEq C] [DecidableEq J]
  {ξ : Measure Ω} {a : ℝ} {K : Ω → Operator (Occ k × J)}

theorem history_moment_measurable (M : Matrix (Occ k) J ℂ) (q : J → Bool)
    (ha : 1/2 ≤ a) (hk : entrywise K) (he : ∀ ω, evenKernel labelParity q (K ω))
    (R : C → Occ k) (l : List C) (S : Finset H) (p : H → Finset C) (s : H → Occ k)
    (hl : l.Nodup)
    (hd : ∀ h ∈ S, ((activeList l (p h)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ h ∈ S, (activeList l (p h)).toFinset.biUnion R = s h)
    (U : H → Ω → DoubleOp (Occ k × (J × Bool)))
    (hist : ∀ ω, keepBit (K ω) ⊗ₖ keepBit (K ω) =
      ∑ h ∈ S, sector (J × Bool) (s h) * U h ω)
    (w : C → ℝ) (hw : ∀ c ∈ l.toFinset, 0 ≤ w c)
    (hb : ∀ t ∈ supported l S p, recordPrice ξ
      (groupedVector R l S p s quarterAngle U (twinned (attachBit labelParity q M)) t)
      (∏ i ∈ t, w i)) :
    let N := fun ω => Monitoring.evolve (K ω) M
    Integrable (fun ω => Real.exp (trajectoryEntropy a (N ω))) (bornMeasure ξ N) ∧
    (∫ ω, Real.exp (trajectoryEntropy a (N ω)) ∂bornMeasure ξ N) ≤
      Real.exp (∑ c ∈ l.toFinset, w c) := by
  exact history_moment M q ha hk he
    (entrywise.entropy (by linarith only [ha]) (hk.evolve M)) R l S p s hl hd hu U hist w hw hb

end Monitoring
