import Monitoring.InitialBit

/-! Exponential moments from a labelled expansion of the physical propagator. -/
noncomputable section
namespace Monitoring
open Matrix Finset MeasureTheory
open scoped Kronecker
variable {D J Ω : Type*} [Fintype D] [Fintype J] [MeasurableSpace Ω]

theorem entrywise.evolve {K : Ω → Operator (D × J)} (hk : entrywise K)
    (M : Matrix D J ℂ) : entrywise (fun ω => Monitoring.evolve (K ω) M) := by
  intro i j
  simp only [Monitoring.evolve,of_apply]
  exact Finset.measurable_sum _ fun a _ => (hk (i,j) a).mul measurable_const

theorem measurable_weight {M : Ω → Matrix D J ℂ} (hm : entrywise M) :
    Measurable (fun ω => probabilityWeight (M ω)) := by
  apply Complex.continuous_re.measurable.comp
  simp only [Matrix.trace,diag_apply]
  exact Finset.measurable_sum _ fun a _ => (hm.product hm.adjoint) a a

variable {k : ℕ} {C H : Type*} [DecidableEq C] [DecidableEq J]
  {ξ : Measure Ω} {a : ℝ} {K : Ω → Operator (Occ k × J)}

theorem history_moment (M : Matrix (Occ k) J ℂ) (q : J → Bool)
    (ha : 1/2 ≤ a) (hk : entrywise K) (he : ∀ ω, evenKernel labelParity q (K ω))
    (hs : Measurable (fun ω => trajectoryEntropy a (Monitoring.evolve (K ω) M)))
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
  have g := marks_of_histories univ R l S p s hl hd
    (by simpa only [univ_inter] using hu) quarterAngle U
    (twinned (attachBit labelParity q M))
    (fun ω => keepBit (K ω) ⊗ₖ keepBit (K ω)) hist w hb
  simp only [input_swap q (he _) M] at g
  obtain ⟨hi,h⟩ := swap_integral ha (measurable_weight (hk.evolve M)) hs g.fin
  exact ⟨hi,h.trans (g.estimate hw le_rfl)⟩

end Monitoring
