import Monitoring.SectorVacancy
import Monitoring.SectorBlocks
import Monitoring.ClipLower

/-! Degree bounds for the unweighted right-frame occupation law.
The changed frame may depend on the same record as the matrix K. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
variable {k : ℕ} {E : Type*} [Fintype E] {s : ℝ} {K : Mat k} {t : Data k}

theorem vacuum_rotated (P : Oriented k) (I : Occ k) (X : Matrix (Occ k) E ℂ) :
    probabilities P (rotate P (word (label I)) * X) ∅ = probabilities P X I := by
  have e : (matrixOf P)ᴴ * (rotate P (word (label I)) * X) =
      word (label I) * ((matrixOf P)ᴴ * X) := by
    simp only [rotate,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixOf P)ᴴ (matrixOf P),
      Matrix.mul_eq_one_comm.mp (unitOf P),Matrix.one_mul]
  change Clip.weight (fun j => ((matrixOf P)ᴴ * (rotate P (word (label I)) * X)) ∅ j) =
    Clip.weight (fun j => ((matrixOf P)ᴴ * X) I j)
  rw [e,vacuum_weight]

theorem vacuum_cost (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) :
    s^2 * probabilities t.2.1 X ∅ ≤ probabilityWeight (K * X) := by
  have e : probabilities t.1 (K * X) ∅ = s^2 * probabilities t.2.1 X ∅ := by
    rw [probabilities,rows_normal eq,weight_factor,probabilities]
    simp [singularProduct]
  rw [← e,← probabilities_sum t.1]
  exact single_le_sum (f := probabilities t.1 (K * X)) (fun _ _ => Clip.weight_nn _)
    (mem_univ _)

theorem single_cost (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) (I : Occ k) :
    probabilityWeight (K * X) * broad t s X K I ≤
      probabilityWeight (K * rotate t.2.1 (word (label I)) * X) := by
  by_cases h : probabilityWeight (K * X) = 0
  · rw [h,zero_mul]
    exact Monitoring.weight_nn _
  rw [broad,unweighted,mul_div_cancel₀ _ h,Matrix.mul_assoc]
  have hv := vacuum_cost eq (rotate t.2.1 (word (label I)) * X)
  rwa [vacuum_rotated] at hv

theorem cost_degree (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) (d : ℕ) :
    probabilityWeight (K * X) * (∑ I : Occ k with I.card = d, broad t s X K I) ≤
      ∑ J : Index k with J.card = d, probabilityWeight (K * word J * X) := by
  let f : Occ k ↪ Index k := ⟨label, label_injective k⟩
  let a := univ.filter (fun I : Occ k => I.card = d)
  let b := univ.filter (fun J : Index k => J.card = d)
  let F := fun J : Index k => probabilityWeight (K * rotate t.2.1 (word J) * X)
  have sub : a.map f ⊆ b := by
    intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(label_card I).trans (mem_filter.mp hi).2⟩
  rw [Finset.mul_sum,← degree_weight t.2.1]
  refine le_trans (b := ∑ J ∈ a.map f, F J) ?_ ?_
  · rw [sum_map]
    exact sum_le_sum fun I _ => single_cost eq X I
  · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Monitoring.weight_nn _

end Monitoring.Sector
