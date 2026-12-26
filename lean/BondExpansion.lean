import BondHistories

/-! Vanishing histories may be removed before selecting components.
A surviving history is assigned its final odd subsets, with their
union and disjointness checked against the intended region. -/
noncomputable section
namespace Monitoring.Bond.Histories
open Matrix Finset Twist Frame Clip Sector
open scoped Classical

variable {k : ℕ} {Ω J H C : Type*} [DecidableEq J] [Fintype J] {K : Ω → Mat k}
    (F : Histories J H K)

def term (i : H) (ω : Ω) :=
  sector J (F.up i) * F.map i ω * sector J (F.down i)

def live : Finset H := F.S.filter (fun i => ∃ ω, F.term i ω ≠ 0)

theorem survive {i : H} (h : i ∈ F.live) : i ∈ F.S ∧ ∃ ω, F.term i ω ≠ 0 :=
  mem_filter.mp h

theorem live_sum (ω : Ω) : pairOp J (K ω) = ∑ i ∈ F.live, F.term i ω := by
  rw [F.recover]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  exact Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hi,ω,he⟩)

variable [DecidableEq C]

def expansion (l : List (Fin k)) (R : C → Occ k) (L : List C) (p : H → Finset C)
    (hL : L.Nodup)
    (hd : ∀ i ∈ F.live, ((activeList L (p i)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ i ∈ F.live, (activeList L (p i)).toFinset.biUnion R = l.toFinset ∩ F.up i) :
    Twist.Expansion C H J K l := by
  refine ⟨R,L,F.live,p,F.up,hL,hd,hu,
    fun i ω => F.map i ω * sector J (F.down i),?_⟩
  intro ω
  simpa only [term,Matrix.mul_assoc] using F.live_sum ω

end Monitoring.Bond.Histories