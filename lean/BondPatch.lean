import BondFamily

/-! A horizontal patch is the actual connected set in one selected
edge set. Its selected edges satisfy the cut definition used in the
tree estimate, including loops and multiple bonds. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation Frontier
open scoped Classical
variable {I : Type*} {k : ℕ} {ends : I → Occ k} {F : Finset I} {x y z : Fin k}

def along (ends : I → Occ k) (F : Finset I) (x y : Fin k) : Prop :=
  ∃ e ∈ F, x ∈ ends e ∧ y ∈ ends e

def patch (ends : I → Occ k) (F : Finset I) (x : Fin k) :=
  univ.filter (ReflTransGen (along ends F) x)

theorem mem_patch : y ∈ patch ends F x ↔ ReflTransGen (along ends F) x y := by
  simp [patch]

theorem patch_start (ends : I → Occ k) (F : Finset I) (x : Fin k) : x ∈ patch ends F x :=
  mem_patch.mpr .refl

theorem patch_step {e : I} (hy : y ∈ patch ends F x) (he : e ∈ F)
    (h1 : y ∈ ends e) (h2 : z ∈ ends e) : z ∈ patch ends F x :=
  mem_patch.mpr ((mem_patch.mp hy).tail ⟨e,he,h1,h2⟩)

theorem patch_eq (hy : y ∈ patch ends F x) : patch ends F x = patch ends F y := by
  have hsym : Symmetric (along ends F) := by
    rintro _ _ ⟨e,he,hx,hz⟩
    exact ⟨e,he,hz,hx⟩
  ext w
  rw [mem_patch,mem_patch]
  exact ⟨fun hw => (ReflTransGen.symmetric hsym (mem_patch.mp hy)).trans hw,
    fun hw => (mem_patch.mp hy).trans hw⟩

variable [Fintype I] [DecidableEq I]

theorem patch_reached (ends : I → Occ k) (F : Finset I) (x : Fin k) :
    Reached ends {x} (F ∩ touched ends (patch ends F x)) := by
  intro u hu
  by_contra hn
  have add (e : I) (he : e ∈ F) (y : Fin k) (hy : y ∈ patch ends F x)
      (h1 : y ∈ {x} ∪ u.biUnion ends) (h2 : y ∈ ends e) : e ∈ u := by
    by_contra h
    exact hn ⟨e,mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,mem_touched.mpr ⟨y,hy,h2⟩⟩,h⟩,y,h1,h2⟩
  have all (y : Fin k) (hy : y ∈ patch ends F x) : y ∈ {x} ∪ u.biUnion ends := by
    have h := mem_patch.mp hy
    clear hy
    induction h with
    | refl => exact mem_union_left _ (mem_singleton_self _)
    | @tail y z h a ih =>
      obtain ⟨e,he,h1,h2⟩ := a
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,add e he _ (mem_patch.mpr h) ih h1,h2⟩)
  apply hu.2
  intro e he
  obtain ⟨he,hg⟩ := mem_inter.mp he
  obtain ⟨y,hy,h2⟩ := mem_touched.mp hg
  exact add e he y hy (all y hy) h2

theorem patch_support (ends : I → Occ k) (F : Finset I) (x : Fin k) :
    patch ends F x = {x} ∪ (F ∩ touched ends (patch ends F x)).biUnion ends := by
  ext y
  constructor
  · intro hy
    rcases mem_patch.mp hy with _|⟨h,a⟩
    · exact mem_union_left _ (mem_singleton_self _)
    obtain ⟨e,he,_,h2⟩ := a
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨e,mem_inter.mpr ⟨he,mem_touched.mpr ⟨y,hy,h2⟩⟩,h2⟩)
  intro hy
  rcases mem_union.mp hy with hy|hy
  · rw [mem_singleton.mp hy]
    exact patch_start _ _ _
  obtain ⟨e,he,h2⟩ := mem_biUnion.mp hy
  obtain ⟨z,hz,h1⟩ := mem_touched.mp (mem_inter.mp he).2
  exact patch_step hz (mem_inter.mp he).1 h1 h2

end Monitoring.Bond
