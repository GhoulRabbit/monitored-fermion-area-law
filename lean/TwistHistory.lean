import TwistOccupations
import GroupedRecords
import Transport

/-! From a labelled two-copy expansion to the actual real exponential.
The input price is for each supported family jointly, before taking
absolute values over distinct histories. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory
open scoped Kronecker
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

def pairOp (J : Type*) [DecidableEq J] (K : Mat k) : DoubleOp (Occ k × J) :=
  onFirst J K ⊗ₖ onFirst J K

theorem pairOp_join (K : Mat k) (X Y : Matrix (Occ k) J ℂ) :
    applyTwin (pairOp J K) (join X Y) = join (K * X) (K * Y) := by
  symm
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [pairOp,applyTwin,pairVec,mulVec,dotProduct,onFirst,Fintype.sum_prod_type,
    kronecker_apply,one_apply,join,Matrix.mul_apply,mul_ite,ite_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

variable {Ω C H : Type*} [MeasurableSpace Ω] [DecidableEq C]
    {ξ : Measure Ω} {K : Ω → Mat k} {l : List (Fin k)} {θ : ℝ}

def physicalMarks (hl : l.Nodup)
    (R : C → Occ k) (L : List C) (S : Finset H) (p : H → Finset C) (s : H → Occ k)
    (hL : L.Nodup)
    (hd : ∀ h ∈ S, ((activeList L (p h)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ h ∈ S, (activeList L (p h)).toFinset.biUnion R = l.toFinset ∩ s h)
    (U : H → Ω → DoubleOp (Occ k × J))
    (he : ∀ ω, pairOp J (K ω) = ∑ h ∈ S, sector J (s h) * U h ω)
    (X Y : Matrix (Occ k) J ℂ) (w : C → ℝ)
    (hb : ∀ t ∈ supported L S p,
      recordPrice ξ (groupedVector R L S p s θ U (join X Y) t) (∏ i ∈ t, w i)) :
    Marks L.toFinset w ξ
      (fun ω => schmidtSum (boost θ l (join (K ω * X) (K ω * Y)))) := by
  have h := marks_of_histories l.toFinset R L S p s hL hd hu θ U (join X Y)
    (fun ω => pairOp J (K ω)) he w hb
  simpa only [pairOp_join,flow_real θ l hl] using h

end Monitoring.Twist
