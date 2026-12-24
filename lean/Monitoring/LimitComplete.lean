import Monitoring.LimitEntries

/-! The Gram integral of the record operators is continuous in L².
Exact normalization is needed only at finite resolution. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}
variable {K : Ω → Mat k} {B : ℕ → Ω → Mat k}

open scoped InnerProductSpace

theorem square.gram (h : square ξ K) (i j : Occ k) :
    Integrable (fun ω => ((K ω)ᴴ * K ω) i j) ξ ∧
    (∫ ω, ((K ω)ᴴ * K ω) i j ∂ξ) =
      ∑ l, ⟪(h l i).toLp _,(h l j).toLp _⟫_ℂ := by
  have hp (l : Occ k) (_ : l ∈ univ) := (toL2_inner (h l i) (h l j)).1
  simp only [Matrix.mul_apply,conjTranspose_apply]
  refine ⟨integrable_finset_sum univ hp,?_⟩
  rw [integral_finset_sum univ hp]
  exact sum_congr rfl fun l _ => (toL2_inner (h l i) (h l j)).2

theorem strong.gram (h : strong ξ B K) (hb : ∀ r, square ξ (B r))
    (hk : entrywise K) (i j : Occ k) :
    Tendsto (fun r => ∫ ω, ((B r ω)ᴴ * B r ω) i j ∂ξ) atTop
      (𝓝 (∫ ω, ((K ω)ᴴ * K ω) i j ∂ξ)) := by
  let hs := h.entries hb hk
  have hx (l i : Occ k) := toL2_limit (fun r => hb r l i) (hs l i) (h.coordinate l i)
  rw [(hs.gram i j).2]
  simp_rw [fun r => ((hb r).gram i j).2]
  exact tendsto_finset_sum univ fun l _ => (hx l i).inner (hx l j)

theorem strong.complete (h : strong ξ B K) (hb : ∀ r, Sector.complete ξ (B r))
    (hk : entrywise K) : Sector.complete ξ K := by
  have hsq (r : ℕ) := entries_L2 (hb r)
  refine ⟨hk,fun i j => ⟨((h.entries hsq hk).gram i j).1,?_⟩⟩
  have he := h.gram hsq hk i j
  simp_rw [fun r => ((hb r).2 i j).2] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

end Monitoring.Approximation
