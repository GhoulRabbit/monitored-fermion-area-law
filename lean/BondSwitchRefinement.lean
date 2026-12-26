import BondRefinement
import BondLimitSelection
import BondEulerWord

/-! A limiting signed family constructed from finite Euler words.
Only the finitely many real switches require comparison estimates.
The finite products need not be exactly complete on each grid. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Frame Clip Sector Approximation
open scoped Kronecker
variable {I : Type*} [DecidableEq I] {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {ξ : Measure Ω} {l : List I} {R c h ν τ : ℝ}
    {W : ℕ → (I → ℂ) → Ω → Mat k} {K : Ω → Mat k}

theorem switch_le_one {y : I → ℂ} (hy : y ∈ switches l) (i : I) : ‖y i‖ ≤ 1 := by
  classical
  induction l generalizing y with
  | nil =>
    rw [switches,mem_singleton] at hy
    simp [hy]
  | cons e l ih =>
    rw [switches] at hy
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp hy
    have hs := ih hz
    simp only [mem_insert,mem_singleton] at he
    by_cases hi : i = e
    · subst i
      rcases he with rfl|rfl|rfl <;> simp
    rcases he with rfl|rfl|rfl <;> simp [Function.update_of_ne hi,hs]

theorem vector_rows (hk : vectorBound ξ K c) :
    MemLp (fun ω => rowsOf (K ω)) 2 ξ := by
  apply rows_of_square hk.1
  intro i j
  let v := fun a => (1 : Mat k) a j
  apply (memLp_two_iff_integrable_sq_norm (hk.1 i j).aestronglyMeasurable).mpr
  apply (hk.2 v).1.mono' (((hk.1 i j).norm.pow_const 2).aestronglyMeasurable)
  apply Eventually.of_forall
  intro ω
  have he : K ω *ᵥ v = fun a => K ω a j := by
    funext a
    exact congrArg (fun M : Mat k => M a j) (Matrix.mul_one (K ω))
  rw [he,Real.norm_of_nonneg (sq_nonneg _),squareMass,← Complex.normSq_eq_norm_sq]
  exact single_le_sum (f:=fun a => Complex.normSq (K ω a j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ _)

theorem construct_switches (hr : 1 ≤ R)
    (hw : ∀ n, AnalyticBlock ξ l R (W n) c)
    (hg : ∀ y ∈ switches l, Refinement ξ (fun n => W n y)) :
    ∃ U : (I → ℂ) → Ω → Mat k,
      UniformApprox ξ l U R c ∧ (∀ y ∈ switches l, entrywise (U y)) ∧
      (∀ y ∈ switches l, strong ξ (fun n => W n y) (U y)) := by
  classical
  have hall (y : I → ℂ) : ∃ V : Ω → Mat k,
      entrywise V ∧ (y ∈ switches l → strong ξ (fun n => W n y) V) := by
    by_cases hy : y ∈ switches l
    · obtain ⟨V,hV,hs⟩ := (hg y hy).limit_rows (fun n =>
        vector_rows ((hw n).cost y (fun i _ => (switch_le_one hy i).trans hr)))
      exact ⟨V,hV,fun _ => hs⟩
    exact ⟨fun _ => 0,constant_entries _,fun h => False.elim (hy h)⟩
  choose U hu hs using hall
  refine ⟨U,⟨W,hw,?_⟩,fun y _ => hu y,hs⟩
  intro y hy
  exact (hs y hy).in_measure (fun n => (hw n).entries y) (hu y)

theorem euler_limit (hr : 1 ≤ R)
    (hw : ∀ n, ∃ a b, EulerWord l R ξ (W n) a b ∧
       a ≤ l.length * τ * h ∧ b ≤ l.length * τ * ν)
    (hg : ∀ y ∈ switches l, Refinement ξ (fun n => W n y)) :
    ∃ U : (I → ℂ) → Ω → Mat k,
      UniformApprox ξ l U R (fullRate l R h ν τ) ∧ (∀ y ∈ switches l, entrywise (U y)) ∧
      (∀ y ∈ switches l, strong ξ (fun n => W n y) (U y)) := by
  apply construct_switches hr _ hg
  intro n
  obtain ⟨_,_,hw',ha,hb⟩ := hw n
  exact hw'.total hr ha hb

end Monitoring.Bond