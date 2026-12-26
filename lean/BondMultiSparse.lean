import BondMultiParts

/-! Every visited isolated vertex is odd at the lower boundary.
A nontrivial path reaches it vertically. The root case uses
the actual final upper bit, followed by local parity conservation. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g q : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I} {D : Occ k}

theorem tile_empty (hg : balanced ends g) {j : Fin (n+1)} {x : Fin k} :
    (tileAt hg (j,x)).used = ∅ ↔ x ∉ (read n g j.val).1.1.biUnion ends := by
  constructor
  · intro he hx
    obtain ⟨e,he',hx⟩ := mem_biUnion.mp hx
    have ha : e ∈ (tileAt hg (j,x)).used :=
      mem_inter.mpr ⟨he',mem_touched.mpr ⟨x,tile_start hg (j,x),hx⟩⟩
    rw [he] at ha
    simp at ha
  intro hx
  apply Classical.byContradiction
  intro hn
  let b := tileAt hg (j,x)
  have hz : b.zone = b.used.biUnion ends := b.zone_eq.trans (b.reaches.same_support hn)
  have hx' : x ∈ b.zone := tile_start hg (j,x)
  rw [hz] at hx'
  obtain ⟨e,he,hx''⟩ := mem_biUnion.mp hx'
  exact hx (mem_biUnion.mpr ⟨e,(mem_inter.mp he).1,hx''⟩)

theorem solo_iff {x : Fin k} {F : Finset I} :
    x ∈ solo ends D (F ∩ touched ends D) ↔ x ∈ D ∧ x ∉ F.biUnion ends := by
  rw [solo,mem_sdiff]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun he => h ?_⟩
    obtain ⟨e,he,ha⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨e,mem_inter.mpr ⟨he,mem_touched.mpr ⟨x,hx,ha⟩⟩,ha⟩
  rintro ⟨hx,h⟩
  refine ⟨hx,fun he => h ?_⟩
  obtain ⟨e,he,ha⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨e,(mem_inter.mp he).1,ha⟩

theorem band_sparse (hg : balanced ends g) (t : Finset (Key n k I)) (j : Fin (n+1)) :
    (band hg t j).biUnion sparse = solo ends (sites (footprint t) j.val)
      ((read n g j.val).1.1 ∩ touched ends (sites (footprint t) j.val)) := by
  ext x
  rw [solo_iff]
  constructor
  · intro hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    unfold sparse at hx
    split at hx
    next he =>
      have hz : (tileAt hg (j,y)).zone = {y} ∪ (tileAt hg (j,y)).used.biUnion ends :=
        patch_support _ _ _
      rw [hz,he] at hx
      have hy' : x = y := by simpa using hx
      subst x
      exact ⟨hy,(tile_empty hg).mp he⟩
    simp at hx
  rintro ⟨hx,he⟩
  refine mem_biUnion.mpr ⟨tileAt hg (j,x),mem_image_of_mem (fun z => tileAt hg (j,z)) hx,?_⟩
  rw [sparse,if_pos ((tile_empty hg).mpr he)]
  exact tile_start hg (j,x)

theorem solo_odd (hg : balanced ends g) (hs : Symmetric (Step ends g))
    (ht : t ⊆ marks ends D g) (j : Fin (n+1)) :
    solo ends (sites (footprint t) j.val)
      ((read n g j.val).1.1 ∩ touched ends (sites (footprint t) j.val)) ⊆
      sites (footprint t) j.val ∩ (read n g j.val).2.2 := by
  intro x hx
  obtain ⟨hx,he⟩ := solo_iff.mp hx
  refine mem_inter.mpr ⟨hx,?_⟩
  have h1 := (hg j).1 x
  rw [incident_outside he,mul_one] at h1
  have h2 := (bit_equal h1).mp
  obtain ⟨c,hc,ha⟩ := mem_biUnion.mp (mem_sites.mp hx)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht hc)
  have hpath : ReflTransGen (Step ends g) (crown n y) (j,x) := mem_cluster.mp ha
  rcases hpath.cases_tail with eq|⟨b,_,hst⟩
  · have hj : j.val = n := congrArg (fun z => z.1.val) eq
    have hy' : x = y := congrArg Prod.snd eq
    apply h2
    rw [hy',hj]
    exact (mem_inter.mp hy).2
  rcases hs hst with ⟨_,e,he',hx',_⟩|⟨_,_,hu⟩|⟨_,_,hl⟩
  · exact False.elim (he (mem_biUnion.mpr ⟨e,he',hx'⟩))
  · exact h2 hu
  exact hl

end Monitoring.Bond