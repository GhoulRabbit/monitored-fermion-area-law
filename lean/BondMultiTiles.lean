import BondSingleLayer

/-! The decoder may have chosen a different nonzero tape. Its
horizontal tiles coincide with the actual ones, as paths through
the horizontal graph can be checked inside the key's support. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g q : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I} {D : Occ k}

theorem sameOn.horiz {r z : Cell n k} (h : sameOn ends (cluster ends g r) g q)
    (hz : z ∈ cluster ends g r) : zoneAt ends g z ⊆ zoneAt ends q z := by
  intro x hx
  have hp := mem_patch.mp hx
  clear hx
  induction hp with
  | refl => exact patch_start _ _ _
  | @tail y w hy hs ih =>
    obtain ⟨e,he,hy',hw⟩ := hs
    have h1 : (z.1,y) ∈ cluster ends g r :=
      mem_cluster.mpr ((mem_cluster.mp hz).trans (along_step ends g z (x:=y) (mem_patch.mpr hy)))
    have h2 := ((local_iff.mp h _ h1).1 e hy').1.mpr he
    exact patch_step ih h2 hy' hw

theorem sameOn.tile {r z : Cell n k} (h : sameOn ends (cluster ends g r) g q)
    (hg : balanced ends g) (hq : balanced ends q) (hz : z ∈ cluster ends g r) :
    tileAt hg z = tileAt hq z := by
  have h1 := h.horiz hz
  have h2 : sameOn ends (cluster ends q r) q g := by
    rw [← h.fixed,key_iff.symm]
    exact (key_iff.mpr h).symm
  have eq := Subset.antisymm h1 (h2.horiz (h.fixed ▸ hz))
  have hs (x : Fin k) (hx : x ∈ zoneAt ends g z) : cellEq ends g q (z.1,x) :=
    local_iff.mp h _ (tile_in hg hz rfl hx)
  have hf : reserved (touched ends (zoneAt ends g z)) (zoneAt ends g z)
      (read n g z.1.val) (read n q z.1.val) := by
    refine ⟨⟨?_,?_⟩,fun x hx => (hs x hx).2.1,fun x hx => (hs x hx).2.2⟩
    · ext e
      by_cases hh : e ∈ touched ends (zoneAt ends g z)
      · obtain ⟨x,hx,H⟩ := mem_touched.mp hh
        simpa only [mem_inter,hh,and_true] using ((hs x hx).1 e H).1
      simp [hh]
    ext e
    by_cases hh : e ∈ touched ends (zoneAt ends g z)
    · obtain ⟨x,hx,H⟩ := mem_touched.mp hh
      simpa only [mem_inter,hh,and_true] using ((hs x hx).1 e H).2
    simp [hh]
  apply Subtype.ext
  simp only [tileAt,← eq,trim_iff.mpr hf]

theorem Describes.actual {p : Finset (Tile ends n) × Fin k} (hp : Describes ends c p)
    (hc : c ∈ marks ends D g) (hg : balanced ends g) : p.1 = pieces hg c.1 := by
  obtain ⟨q,hq,_,_,_,rfl,he⟩ := hp
  rw [he]
  have h : sameOn ends (cluster ends q (crown n p.2)) q g := key_iff.mp (keep_key hc)
  exact image_congr fun _ hz => h.tile hq hg hz

variable [NeZero k]

theorem decode_actual (hh : g ∈ (tape J A U n).S)
    (hc : c ∈ marks ends D g) (hg : balanced ends g) :
    (decode ends c).1 = pieces hg c.1 := by
  apply Describes.actual _ hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  exact decoded ⟨(pieces hg (cluster ends g (crown n x)),x),g,hg,tape_joined hh,
    symmetric_step ends hh,(mem_inter.mp hx).2,rfl,rfl⟩

end Monitoring.Bond