import BondCellFlow
import BondColumns

/-! Full-component movement follows from conservation on each spatial
region isolated by the nonzero bonds of a switch. No list of routes
or component-specific commutation identities is required. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {D : Occ k} {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}

omit [Fintype I] in
theorem switch_support {u : I → ℂ} {l : List I} (hu : u ∈ switches l)
    {e : I} (he : u e ≠ 0) : e ∈ l := by
  induction l generalizing u with
  | nil =>
    rw [switches,mem_singleton] at hu
    exact False.elim (he (by simp [hu]))
  | cons i l ih =>
    by_cases hx : e = i
    · simp [hx]
    rw [switches] at hu
    obtain ⟨y,hy,hu⟩ := mem_biUnion.mp hu
    simp only [mem_insert,mem_singleton] at hu
    refine List.mem_cons_of_mem _ (ih hy ?_)
    rcases hu with rfl|rfl|rfl <;> simpa [Function.update_of_ne hx] using he

theorem cut_upper (hj : joined g) (hc : c ∈ marks ends D g) (j : Fin (n+1)) :
    cutOf c j.succ = (c.2 j).2.1 := by
  rw [cutOf]
  split
  next ht => exact (successive hj hc j ⟨j.succ.val,ht⟩ rfl).symm
  next ht =>
    have he : j = Fin.last n := Fin.ext (by simp only [Fin.val_succ] at ht; simp; omega)
    rw [he]

def regionRule (J : Type*) [Fintype J] [DecidableEq J] (ends : I → Occ k)
    (U : (I → ℂ) → Ω → Mat k) : Prop :=
  ∀ (R : Occ k) (u : I → ℂ), (∀ e, u e ≠ 0 → ∀ x ∈ R, x ∈ ends e → ends e ⊆ R) →
    ∀ ω, Commute (regionG J R) (bondPair J U u ω)

theorem travels_slice (hj : joined g) (ht : t ⊆ marks ends D g) (hc : c ∈ t)
    (j : Fin (n+1)) (hr : regionRule J ends (U j.val)) (ω : Ω) :
    travels (regionG J (cutOf c j.succ)) (regionG J (cutOf c j.castSucc))
      (restricted J ends A U t g j.val ω) := by
  rw [cut_upper hj (ht hc),cut_lower,(layer_masks (ht hc) j).1,(layer_masks (ht hc) j).2]
  unfold restricted slice
  apply through_transport _ _ _ _ (layer_in hc j)
  apply parity_commute
  intro u hu
  refine hr _ _ ?_ ω
  intro e he x hx hi
  have hn : e ∉ A j.val \ touched ends (sites (footprint t) j.val) := by
    intro hn
    exact (mem_sdiff.mp hn).2 (mem_touched.mpr ⟨x,layer_in hc j hx,hi⟩)
  rw [exterior,if_neg hn] at he
  have ha := (mem_inter.mp (mem_toList.mp (switch_support hu he))).1
  exact layer_closed (ht hc) j ha hx hi

theorem odd_slice (hj : joined g) (ht : t ⊆ marks ends D g) (hc : c ∈ t)
    (j : Fin (n+1)) (ω : Ω) (X : Twin k J) :
    oddOn (cutOf c j.succ) (applyTwin (restricted J ends A U t g j.val ω) X) := by
  rw [cut_upper hj (ht hc),(layer_masks (ht hc) j).1]
  unfold restricted slice
  intro x hx
  exact through_odd _ _ _ _ _ x (mem_inter.mpr
    ⟨layer_in hc j (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)

end Monitoring.Bond
