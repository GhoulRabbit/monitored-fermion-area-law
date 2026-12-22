import Monitoring.MarkPath

/-! Transport to any cut and the real exponential bound at the thinnest cut. -/
noncomputable section
namespace Monitoring
open Matrix Finset
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]
variable {a b d : CutLabel k} {l : List (CutLabel k)} {U : DoubleOp (Occ k × J)}

theorem MarkPath.vanish (g : MarkPath a b l U) (hd : d ∈ l) (he : d.2 = ∅)
    (z : ℂ) : markedOp z (regionG J a.2) * U = 0 := by
  obtain ⟨_,P,Q,h,hP,_⟩ := g.cut hd
  rw [he,show regionG J (∅ : Occ k) = 0 by simp [regionG]] at hP
  rw [h,← Matrix.mul_assoc,mark_through_empty hP,Matrix.zero_mul]

theorem MarkPath.insert_at (g : MarkPath a b l U) (hd : d ∈ l)
    (X : Twin k J) (hx : prescribed b.1 X) :
    ∃ P : DoubleOp (Occ k × J), ∃ Y : Twin k J, prescribed d.1 Y ∧
    (∀ j ∈ d.2, oddAt j Y) ∧ applyTwin U X = applyTwin P Y ∧
    ∀ z : ℂ, applyTwin (markedOp z (regionG J a.2)) (applyTwin U X) =
      applyTwin P (applyTwin (markedOp z (regionG J d.2)) Y) := by
  obtain ⟨hs,P,Q,h,hP,_,hq⟩ := g.cut hd
  refine ⟨P,applyTwin Q X,hq X hx,?_,by rw [h,applyTwin_mul],?_⟩
  · intro j hj i m hn
    have e := of_not_not fun he => hn (hq X hx i m he)
    rw [e]
    exact hs hj
  · intro z
    rw [← applyTwin_mul,h,mark_on_interface hP,applyTwin_mul,applyTwin_mul]

theorem MarkPath.rotation (g : MarkPath a b l U) (hd : d ∈ l)
    (X : Twin k J) (hx : prescribed b.1 X) :
    ∃ P : DoubleOp (Occ k × J), ∃ Y Z : Twin k J,
      applyTwin U X = applyTwin P Y ∧
      applyTwin (markedOp quarterAngle (regionG J a.2)) (applyTwin U X) = applyTwin P Z ∧
      schmidtSum Z ≤ 2 * schmidtSum Y := by
  obtain ⟨P,Y,hY,_,e,h⟩ := g.insert_at hd X hx
  exact ⟨P,Y,_,e,h quarterAngle,quarter_cost d.2 hY⟩

theorem MarkPath.minimum (g : MarkPath a b l U) :
    ∃ d ∈ l, ∀ u ∈ l, d.2.card ≤ u.2.card := by
  have hn : l.toFinset.Nonempty := ⟨a,List.mem_toFinset.mpr g.start.1⟩
  obtain ⟨d,h,hmin⟩ := Finset.exists_min_image l.toFinset (fun u => u.2.card) hn
  exact ⟨d,List.mem_toFinset.mp h,fun u hu => hmin u (List.mem_toFinset.mpr hu)⟩

theorem MarkPath.boost_bound (g : MarkPath a b l U) (t : ℝ)
    (X : Twin k J) (hx : prescribed b.1 X) :
    (markedOp t (regionG J a.2) * U = 0) ∨
    ∃ d ∈ l, 0 < d.2.card ∧ (∀ u ∈ l, d.2.card ≤ u.2.card) ∧
      ∃ P : DoubleOp (Occ k × J), ∃ Y Z : Twin k J,
      applyTwin U X = applyTwin P Y ∧
      applyTwin (markedOp t (regionG J a.2)) (applyTwin U X) = applyTwin P Z ∧
      schmidtSum Z ≤ 2 * Real.exp (2 * |t| * d.2.card) * schmidtSum Y := by
  obtain ⟨d,hd,hmin⟩ := g.minimum
  by_cases h : d.2 = ∅
  · exact Or.inl (g.vanish hd h t)
  obtain ⟨P,Y,_,hy,e,hz⟩ := g.insert_at hd X hx
  exact Or.inr ⟨d,hd,card_pos.mpr (nonempty_iff_ne_empty.mpr h),hmin,P,Y,_,e,
    hz t,real_cost d.2 t Y hy⟩

end Monitoring
