import RefineChannel

/-! # Identification of the two paths on an arbitrary nested cell -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}

omit [MeasurableSpace Ω] in
theorem word_point {I Λ : Type*} {F : I → Ω → Mat k} {G : I → Λ → Mat k} {x : Ω}
    {y : Λ} {l : List I} (h : ∀ i ∈ l, F i x = G i y) : word F l x = word G l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i x * word F l x = G i y * word G l y
    rw [h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [MeasurableSpace Ω] in
theorem fine_exact (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (ω : Ω)
    (h : ∀ i < n+m, t i < t (i+1)) :
    fineWord (intervalAtoms D t n m h) (fineOrder J m) (increments W t n m ω) =
      subdivide D W t n m ω := by
  let G := intervalAtoms D t n m h
  let F := coordinate (fun i => (G i).first)
  change word F (reverseTimes m ×ˢ order J) _ = _
  rw [word_product]
  apply word_point
  intro i _
  apply word_point
  intro j _
  have ht : 0 < intervalLength t (n+i.val) := sub_pos.mpr (h _ (by omega))
  unfold F G coordinate Atom.first
  simp only [intervalAtoms,increments,raw_sample,step_normalize ht]
  rfl

omit [MeasurableSpace Ω] in
theorem coarse_exact (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (ω : Ω)
    (h : ∀ i < n+m, t i < t (i+1)) :
    coarseWord (intervalAtoms D t n m h) (coarseOrder J m) (increments W t n m ω) =
      Refine.slice D W (t n) (t (n+m)) ω := by
  let G := intervalAtoms D t n m h
  let F := coordinate (fun i => (G i).second)
  change word F ((order J ×ˢ reverseTimes m).map Prod.swap) _ = _
  rw [word_map,word_product]
  apply word_point
  intro j _
  let S := (D j).coeff (t n) (t (n+m))
  let y := fun l => W j (t l) ω
  have hh := word_merge (D:=fun i : Fin m => F (i,j)) (y:=increments W t n m ω)
    (l:=reverseTimes m) (t:=fun i => intervalLength t (n+i.val))
    (z:=fun i => intervalLength y (n+i.val)) (b:=S.value) (w:=(D j).w)
    (a:=(D j).a) S.left S.right
  rw [cost_times,cost_times] at hh
  apply hh
  intro i _
  have ht : 0 < intervalLength t (n+i.val) := sub_pos.mpr (h _ (by omega))
  unfold F G coordinate Atom.second
  simp only [intervalAtoms,increments,raw_sample,step_normalize ht]
  rfl

end Monitoring.Refine
