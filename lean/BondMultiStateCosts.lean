import BondMultiStates

/-! The integral is finite in the actual state law at every positive order.
The state is normalized outside a null set. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

open scoped ComplexOrder
variable {η : Measure Ω} {K : Ω → Mat (m+n)} {ρ : Mat (m+n)}

omit [NeZero (m+n)] in
theorem physical_integrable (hk : Sector.complete η K)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (ha : 0 < α) :
    Integrable (fun ω => densityEntropy m n α (K ω) hρ) (stateLaw η K ρ) ∧
    (∀ᵐ ω ∂stateLaw η K ρ, 0 < (afterRecord (K ω) ρ).trace.re) := by
  have hy : probabilityWeight hρ.sqrt = 1 := by
    rw [probabilityWeight,root_input hρ,htr,Complex.one_re]
  haveI := hk.probability hy
  have he := hk.1.product (constant_entries hρ.sqrt)
  have hm : entrywise (fun ω => Clip.block m n (K ω * hρ.sqrt)) :=
    fun i j => he (merge m n (i,j.1)) j.2
  rw [stateLaw_eq _ _ hρ]
  constructor
  · simp only [densityEntropy_eq,observed]
    have hi := entropy_integrable (P:=bornMeasure η (fun ω => K ω * hρ.sqrt))
      (lt_min ha (by norm_num : (0:ℝ)<1/2)) (min_le_right _ _) hm
    apply hi.mono' (entrywise.entropy ha.le hm).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (trajectory_nn ha _)]
    exact order_bound ha _
  simp only [root_record _ hρ]
  exact Sector.weight_positive he

omit [NeZero (m+n)] in
theorem conditional_normalization (hk : Sector.complete η K)
    (hρ : ρ.PosSemidef) :
    ∀ᵐ ω ∂stateLaw η K ρ,
      let Z := afterRecord (K ω) ρ
      let T := traceOut m n Z
      0 < Z.trace.re ∧ T.PosSemidef ∧
      (∑ i, (positive_reduction (m:=m) (n:=n) (K ω) hρ).1.eigenvalues i / Z.trace.re) = 1 := by
  rw [stateLaw_eq _ _ hρ]
  filter_upwards [Sector.weight_positive (ξ:=η) (hk.1.product (constant_entries hρ.sqrt))] with ω hw
  have he := positive_reduction (m:=m) (n:=n) (K ω) hρ
  have ht : (afterRecord (K ω) ρ).trace.re = probabilityWeight (K ω * hρ.sqrt) := by
    rw [root_record _ hρ,probabilityWeight]
  refine ⟨ht.symm ▸ hw,he,?_⟩
  have hq : traceOut m n (afterRecord (K ω) ρ) =
      Clip.block m n (K ω * hρ.sqrt) * (Clip.block m n (K ω * hρ.sqrt))ᴴ := by
    rw [root_record _ hρ,traceOut_gram]
  have aux {A B : Mat m} (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A = B) :
      ha.1.eigenvalues = hb.1.eigenvalues := by subst B; rfl
  have hv : he.1.eigenvalues = coefficients (Clip.block m n (K ω * hρ.sqrt)) :=
    aux he (posSemidef_self_mul_conjTranspose (Clip.block m n (K ω * hρ.sqrt))) hq
  change (∑ i, he.1.eigenvalues i / (afterRecord (K ω) ρ).trace.re) = 1
  rw [← sum_div,hv,← weight_sum,block_weight,ht,div_self hw.ne']

end Monitoring.Bond
