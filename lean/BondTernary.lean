import BondSwitchRefinement

/-! Pointwise parity covariance of a common version of all finitely
many limiting switches. Outside the real switch set the version is zero.
All sites and all switches use the same exceptional null set. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Function Frame Clip Sector Approximation
variable {I : Type*} [DecidableEq I] {l : List I}

omit [DecidableEq I] in
theorem toggled_twice (v : I → Bool) (y : I → ℂ) : toggled v (toggled v y) = y := by
  funext i
  cases h : v i <;> simp [toggled,character,h]

theorem toggled_mem (v : I → Bool) {y : I → ℂ} (hy : y ∈ switches l) :
    toggled v y ∈ switches l := by
  classical
  induction l generalizing y with
  | nil =>
    rw [switches,mem_singleton] at hy ⊢
    ext i
    simp [hy,toggled]
  | cons i l ih =>
    rw [switches] at hy
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hy
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [toggled_update] <;>
      apply switches_update (ih hx) <;> cases h : v i <;> simp [character]

theorem toggled_iff (v : I → Bool) {y : I → ℂ} :
    toggled v y ∈ switches l ↔ y ∈ switches l :=
  ⟨fun h => by simpa only [toggled_twice] using toggled_mem v h, toggled_mem v⟩

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω}
  {A : Type*} {p : A → Occ k → Bool} {v : A → I → Bool}
  {U : (I → ℂ) → Ω → Mat k} {W : ℕ → (I → ℂ) → Ω → Mat k}

theorem flip_limit (hf : ∀ j n, Flip (p j) (v j) (W n))
    (hc : ∀ y ∈ switches l, converges ξ (fun n => W n y) (U y)) :
    ∀ᵐ ω ∂ξ, ∀ j, ∀ y ∈ switches l,
      U (toggled (v j) y) ω = grade (p j) (U y ω) := by
  obtain ⟨r,_,ht⟩ := switch_seq hc
  filter_upwards [ht] with ω hω
  intro j y hy
  ext a b
  have he := hω _ (toggled_mem (v j) hy) a b
  simp only [hf j _ _ _,grade_entries] at he
  rw [grade_entries]
  exact tendsto_nhds_unique he (((hω y hy a b).const_mul _).mul_const _)

theorem restore_flip
    (hf : ∀ j n, Flip (p j) (v j) (W n))
    (hw : ∀ n y, entrywise (W n y))
    (hu : ∀ y ∈ switches l, entrywise (U y))
    (hc : ∀ y ∈ switches l, strong ξ (fun n => W n y) (U y)) :
    ∃ V : (I → ℂ) → Ω → Mat k, (∀ j, Flip (p j) (v j) V) ∧
      (∀ y, entrywise (V y)) ∧ (∀ y ∈ switches l, strong ξ (fun n => W n y) (V y)) := by
  classical
  have ha := flip_limit hf (fun y hy =>
    (hc y hy).in_measure (fun n => hw n y) (hu y hy))
  obtain ⟨N,hs,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let V := fun (y : I → ℂ) (ω : Ω) =>
    if y ∈ switches l then (if ω ∈ N then (0:Mat k) else U y ω) else 0
  refine ⟨V,?_,?_,?_⟩
  · intro j y ω
    by_cases hy : y ∈ switches l
    · by_cases hω : ω ∈ N
      · simp only [V,if_pos (toggled_mem (v j) hy),if_pos hy,if_pos hω,map_zero]
      have he : ∀ d, ∀ x ∈ switches l, U (toggled (v d) x) ω = grade (p d) (U x ω) :=
        Classical.byContradiction fun hn => hω (hs hn)
      simp only [V,if_pos (toggled_mem (v j) hy),if_pos hy,if_neg hω,he j y hy]
    have hno := mt (toggled_iff (v j) (l:=l) (y:=y)).mp hy
    simp only [V,if_neg hno,if_neg hy,map_zero]
  · intro y i j
    by_cases hy : y ∈ switches l
    · have H : Measurable (fun ω => if ω ∈ N then (0:ℂ) else U y ω i j) :=
        Measurable.ite hm measurable_const (hu y hy i j)
      convert H using 1
      funext ω
      by_cases hω : ω ∈ N <;> simp [V,hy,hω]
    simp only [V,if_neg hy]
    exact measurable_const
  intro y hy
  unfold strong at hc ⊢
  refine (hc y hy).congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
  have hn : ∀ᵐ ω ∂ξ, ω ∉ N := by simpa [ae_iff] using h0
  filter_upwards [hn] with ω hω
  simp only [Pi.sub_apply,V,if_pos hy,if_neg hω]

end Monitoring.Bond