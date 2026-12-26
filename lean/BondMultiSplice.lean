import BondMultiProduct

/-! Splicing a fresh coordinate with the earlier independent
records is measure preserving, without normalizing the outcomes of
already recorded projections. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier ProbabilityTheory
open scoped Classical
variable {k N : ℕ} {I : Type*} [DecidableEq I]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {U : ℕ → (I → ℂ) → Ω → Mat k}

def spliceAt (i : Fin (N+1)) (p : (Fin (N+1) → Ω) × (Fin (N+1) → Ω)) :=
  fun j => if j = i then p.2 i else p.1 j

theorem splice_measurable (i : Fin (N+1)) :
    Measurable (spliceAt (Ω:=Ω) i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · simp only [spliceAt,h,if_true]
    exact (measurable_pi_apply i).comp measurable_snd
  simp only [spliceAt,if_neg h]
  exact (measurable_pi_apply j).comp measurable_fst

omit [MeasurableSpace Ω] in
theorem splice_preimage (i : Fin (N+1)) (s : Fin (N+1) → Set Ω) :
    spliceAt i ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun j => if j = i then Set.univ else s j)) ×ˢ
        ((fun v : Fin (N+1) → Ω => v i) ⁻¹' s i) := by
  ext p
  simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,spliceAt]
  constructor
  · intro h
    refine ⟨fun j => ?_,by simpa using h i⟩
    by_cases hj : j = i
    · simp [hj]
    simpa [hj] using h j
  rintro ⟨h1,h2⟩ j
  by_cases hj : j = i
  · simpa [hj] using h2
  simpa [hj] using h1 j

theorem splice_preserving (N : ℕ) (η : ℕ → Measure Ω) [∀ i, SigmaFinite (η i)]
    (d : Ω) (i : Fin (N+1)) :
    MeasurePreserving (spliceAt i) ((prefixLaw N η d i.val).prod (recordLaw N η i.val))
      (prefixLaw N η d (i.val+1)) := by
  let ρ := fun r (j : Fin (N+1)) => if j.val < r then η j.val else Measure.dirac d
  haveI : ∀ r j, SigmaFinite (ρ r j) := by
    intro r j
    unfold ρ
    split <;> infer_instance
  refine ⟨splice_measurable i,?_⟩
  change (((Measure.pi (ρ i.val)).prod (recordLaw N η i.val)).map (spliceAt i)) =
    Measure.pi (ρ (i.val+1))
  refine (Measure.pi_eq (μ:=ρ (i.val+1)) ?_).symm
  intro s hs
  rw [Measure.map_apply (splice_measurable i) (MeasurableSet.univ_pi hs),
    splice_preimage,Measure.prod_prod,Measure.pi_pi]
  have ht : recordLaw N η i.val ((fun v : Fin (N+1) → Ω => v i) ⁻¹' s i) = η i.val (s i) :=
    (eval_diagonal (η i.val) i).measure_preimage (hs i).nullMeasurableSet
  rw [ht,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => ρ (i.val+1) j (s j)) (mem_univ i)]
  have hi : ρ i.val i (if i = i then Set.univ else s i) = 1 := by simp [ρ]
  rw [hi,mul_one]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have hn := (mem_erase.mp hj).1
    have hnv : j.val ≠ i.val := fun h => hn (Fin.ext h)
    simp only [if_neg hn,ρ,show j.val < i.val+1 ↔ j.val < i.val by omega]
  simp [ρ]

omit [DecidableEq I] in
theorem product_independent (N : ℕ) (η : ℕ → Measure Ω) [∀ i, SigmaFinite (η i)]
    (d : Ω) (K : ℕ → (I → ℂ) → Ω → Mat k) :
    independentLayers (prefixLaw N η d) (recordLaw N η) (liftLayer N K) N := by
  intro r hr
  let i : Fin (N+1) := ⟨r,by omega⟩
  refine ⟨spliceAt i,splice_preserving N η d i,?_,?_⟩
  · intro u p
    simp [liftLayer,spliceAt,i,min_eq_left hr]
  intro j hj u p
  have hne : (⟨min j N,by omega⟩ : Fin (N+1)) ≠ i := by
    intro he
    have := congrArg Fin.val he
    simp only [i] at this
    omega
  simp only [liftLayer,spliceAt,if_neg hne]

end Monitoring.Bond
