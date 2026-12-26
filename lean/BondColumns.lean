import BondDecode

/-! Construct every column directly from nonzero physical histories.
The odd sets at cuts 0 to n are the lower faces of the corresponding
layers, and cut n+1 is the final upper face. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation Frontier Search Search.Ports Frame
open scoped Classical
variable {I J Ω : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {c : Key n k I} {p : Finset (Tile ends n) × Fin k}

def cutOf (c : Key n k I) (j : Fin (n+1+1)) : Occ k :=
  if h : j.val < n+1 then (c.2 ⟨j.val,h⟩).2.2 else (c.2 (Fin.last n)).2.1

omit [DecidableEq I] [Fintype I] in
theorem cut_lower (c : Key n k I) (j : Fin (n+1)) :
    cutOf c j.castSucc = (c.2 j).2.2 := by
  rw [cutOf,dif_pos (by simp : j.castSucc.val < n+1)]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem cut_final (c : Key n k I) :
    cutOf c (Fin.last (n+1)) = (c.2 (Fin.last n)).2.1 := by simp [cutOf]

theorem Describes.cover (hp : Describes ends c p) (j : Fin (n+1)) :
    cutOf c j.castSucc ⊆
      (p.1.filter (fun i => i.time.val = j.val)).biUnion Tile.zone := by
  obtain ⟨h,hb,_,_,_,rfl,he⟩ := hp
  rw [he,cut_lower]
  intro x hx
  have hm : (j,x) ∈ cluster ends h (crown n p.2) := mem_sites.mp (mem_inter.mp hx).2
  exact mem_biUnion.mpr ⟨tileAt hb (j,x),mem_filter.mpr
    ⟨mem_image_of_mem _ hm,rfl⟩,tile_start _ _⟩

variable [NeZero k] [Fintype J] [DecidableEq J] {U : ℕ → (I → ℂ) → Ω → Mat k}

def terminal (n : ℕ) (j : ℕ) : Port n k :=
  (crown n (if h : j < k then ⟨j,h⟩ else 0),true)

omit [Fintype I] [DecidableEq I] in
theorem terminal_eq (n : ℕ) (x : Fin k) : terminal (k:=k) n x.val = (crown n x,true) := by
  simp [terminal,x.isLt]

set_option maxHeartbeats 850000 in
def rawColumns (s : Finset (Key n k I)) (hs : ∀ c ∈ s, Describes ends c (decode ends c)) :
    ColumnData (Tile ends n) (Port n k) ends k (n+1) s := by
  let O : Occupied (ports ends n) s :=
    ⟨fun c => (decode ends c).1,fun c hc => (hs c hc).complete,
      fun _ hc _ hd he => (hs _ hc).unique (hs _ hd) he⟩
  refine ⟨ports ends n,Tile.used,Tile.odd,Tile.up,Tile.board ends n,feeds ends n,
    O,fun c => (decode ends c).2.val,terminal n,
    fun c _ => mem_range.mpr (decode ends c).2.isLt,?_,?_,id,
    fun c j => if Describes ends c (decode ends c) then cutOf c j else ∅,?_⟩
  · intro c hc
    dsimp only [O]
    rw [terminal_eq]
    exact (hs c hc).hit
  · intro c _ i _
    exact i.time.isLt
  intro c j
  dsimp only [O]
  by_cases hp : Describes ends c (decode ends c)
  · rw [if_pos hp]
    intro x hx
    obtain ⟨b,hb,he⟩ := mem_biUnion.mp (hp.cover j hx)
    refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩,?_⟩
    change x ∈ ((Tile.board ends n).sites b).image id
    rw [image_id]
    change x ∈ {b.origin} ∪ b.used.biUnion ends
    rw [← b.zone_eq]
    exact he
  rw [if_neg hp]
  exact empty_subset _

def columnData (J : Type*) [Fintype J] [DecidableEq J] (A : ℕ → Finset I)
    (n : ℕ) (l : List (Fin k))
    (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j)) :
    ColumnData (Tile ends n) (Port n k) ends k (n+1) (components J ends A U n l).L.toFinset :=
  rawColumns _ (fun _ hc => list_describes (A:=A) (J:=J) (n:=n) (l:=l) hf hc)

end Monitoring.Bond
