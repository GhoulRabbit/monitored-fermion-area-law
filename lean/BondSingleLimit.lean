import BondSingle
import BondApprox

/-! The estimate for a single amplified record map, in the original
variables of the physical equation. Only Boolean switches appear in
the statement of the conclusion. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Approximation Frame Clip Sector
open scoped Kronecker ComplexConjugate
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ]
    {k : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    {l : List I} {R h ν τ : ℝ}
    {K : (I → ℂ) → Ω → Mat k} {B : ℕ → (I → ℂ) → Ω → Mat k}

def physical (K : (I → ℂ) → Ω → Mat k) (s : Finset I)
    (X : Operator (Occ k × J)) (ω : Ω) :=
    ∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) •
      (amp J (K (activate t) ω) * X * (amp J (K (activate t) ω))ᴴ)

omit [SFinite ξ] [MeasurableSpace Ω] in
theorem physical_eq (hl : l.Nodup) (K : (I → ℂ) → Ω → Mat k)
    (X : Operator (Occ k × J)) :
    mixed l (extension K X) 0 = physical K l.toFinset X := by
  funext ω
  rw [mixed_zero hl]
  simp only [coefficient,extension,mirror_activate,physical]

omit [SFinite ξ] in
theorem physical_entries (hk : ∀ s ⊆ l.toFinset, entrywise (K (activate s)))
    (X : Operator (Occ k × J)) :
    entrywise (physical K l.toFinset X) := by
  intro a b
  simp only [physical,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro s hs
  have hm := amp_entries (J:=J) (hk s (mem_powerset.mp hs))
  exact measurable_const.mul (((hm.product (constant_entries X)).product hm.adjoint) a b)

omit [SFinite ξ] [MeasurableSpace Ω] in
theorem physical_limit {ω : Ω}
    (hc : ∀ s ∈ l.toFinset.powerset, ∀ a b,
      Tendsto (fun n => B n (activate s) ω a b) atTop (𝓝 (K (activate s) ω a b)))
    (X : Operator (Occ k × J)) (a b : Occ k × J) :
    Tendsto (fun n => physical (B n) l.toFinset X ω a b) atTop
      (𝓝 (physical K l.toFinset X ω a b)) := by
  simp only [physical, Matrix.sum_apply,Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply,amp,kronecker_apply,conjTranspose_apply,Complex.star_def]
  apply tendsto_finset_sum
  intro t ht
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro i _
  apply Tendsto.mul
  · exact tendsto_finset_sum _ fun j _ => ((hc t ht _ _).mul_const _).mul_const _
  exact (Complex.continuous_conj.tendsto _).comp ((hc t ht _ _).mul_const _)

theorem Approx.single (p : Approx ξ l K h ν τ) (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ s ⊆ l.toFinset, entrywise (K (activate s))) (X : Operator (Occ k × J)) :
    recordPrice ξ (physical K l.toFinset X)
      (Monitoring.price R h ν τ ^ l.length * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := boolean_seq hc
  refine price_limit (X:=fun n => physical (B (r n)) l.toFinset X)
    ?_ ?_ (physical_entries hk X) ?_
  · exact mul_nonneg (pow_nonneg
      (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hr.le)) _) (schmidt_nonneg _)
  · intro n
    have hn := (hb (r n)).single hr hl X
    rw [physical_eq hl] at hn
    exact hn
  filter_upwards [ht] with ω hω
  exact physical_limit (B:=fun n => B (r n)) hω X

end Monitoring.Bond