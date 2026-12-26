import BondWordLimit

/-! A layer is a record-dependent list of quadratic rotations and
single-site readouts. One specified graph determines the switches
in every summand, including when a bond is switched off. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame
open scoped symmDiff Classical
variable {I Ω : Type*} {k : ℕ} {ends : I → Occ k}
    {i j : Mode k} {a : (I → ℂ) → ℂ}

def onGraph (ends : I → Occ k) (i j : Mode k) (a : (I → ℂ) → ℂ) : Prop :=
  (i.1 = j.1 ∧ ∃ z, ∀ y, a y = z) ∨
  (i.1 ≠ j.1 ∧ ∃ e, ends e = {i.1,j.1} ∧ ∃ z, ∀ y, a y = y e * z)

def pulse (ends : I → Occ k) (F : (I → ℂ) → Frame.Step k) : Prop :=
  (∃ i a b, ∀ y, F y = .readout i a b) ∨
  (∃ (s : ℕ) (a : Fin s → (I → ℂ) → ℂ) (i j : Fin s → Mode k),
    (∀ t, onGraph ends (i t) (j t) (a t)) ∧
    ∀ y, F y = .fixed (NormedSpace.exp ℂ
      (∑ t, a t y • (chainMajorana (i t) * chainMajorana (j t)))))

def gates (ends : I → Occ k) (U : (I → ℂ) → Ω → Mat k) : Prop :=
  ∀ ω, ∃ w : List ((I → ℂ) → Frame.Step k), (∀ F ∈ w, pulse ends F) ∧
    ∀ y, U y ω = runWord (w.map (fun F => F y)) 0

theorem onGraph.active (h : onGraph ends i j a) (y : I → ℂ) (hy : a y ≠ 0) :
    i.1 = j.1 ∨ ∃ e, y e ≠ 0 ∧ i.1 ∈ ends e ∧ j.1 ∈ ends e := by
  rcases h with ⟨he,_⟩ | ⟨_,e,he,z,hz⟩
  · exact Or.inl he
  exact Or.inr ⟨e,fun h => hy (by rw [hz,h,zero_mul]),by simp [he]⟩

theorem pulse.allowed {F : (I → ℂ) → Frame.Step k} (h : pulse ends F) (y : I → ℂ) :
    (F y).allowed (gateSet ends y) := by
  rcases h with ⟨i,a,b,h⟩|⟨s,a,i,j,h,eq⟩
  · rw [h]
    trivial
  rw [eq]
  let l : Fin s → Mode k := fun t => if a t y = 0 then i t else j t
  refine ⟨s,fun t => a t y,i,l,?_,?_⟩
  · intro t
    by_cases ht : a t y = 0
    · exact Or.inl (by simp [l,ht])
    simpa only [l,if_neg ht] using (h t).active y ht
  apply congrArg (NormedSpace.exp ℂ)
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : a t y = 0 <;> simp [l,ht]

theorem gates.realizes {U : (I → ℂ) → Ω → Mat k} (h : gates ends U) : realizes ends U := by
  intro y ω
  obtain ⟨w,hw,he⟩ := h ω
  refine ⟨_,?_,he y⟩
  intro s hs
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hs
  exact (hw F hF).allowed y

theorem single_grade (x : Fin k) (i : Mode k) :
    grade (atSite x) (chainMajorana i) =
      character (decide (x = i.1)) • chainMajorana i := by
  ext r s
  rw [grade_entries,Matrix.smul_apply,majorana_entry]
  by_cases he : s = r ∆ {i.1}
  · subst s
    by_cases hx : x = i.1 <;> by_cases hr : x ∈ r <;>
      simp [atSite,character,mem_symmDiff,hx,hr] <;> simp_all
  simp [he]

theorem onGraph.flip (h : onGraph ends i j a) (y : I → ℂ) (x : Fin k) :
    a (toggled (fun e => decide (x ∈ ends e)) y) • (chainMajorana i * chainMajorana j) =
      grade (atSite x) (a y • (chainMajorana i * chainMajorana j)) := by
  rw [map_smul,grade_mul,single_grade,single_grade,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul]
  congr 1
  rcases h with ⟨he,z,hz⟩|⟨hne,e,he,z,hz⟩
  · by_cases hj : x = j.1 <;> simp [he,hz,character,hj]
  by_cases hi : x = i.1
  · subst x
    simp [toggled,he,hz,hne,character]
  by_cases hj : x = j.1 <;> simp [toggled,he,hz,hi,hj,character,Ne.symm hne]

end Monitoring.Bond
