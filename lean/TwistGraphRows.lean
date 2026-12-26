import Shell
import TwistRate

/-! Transfer the total shell bound to the continuum. The vector of
charges is allowed to change with the mesh, so only the sum of its
entries must be controlled uniformly. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance MeasureTheory
variable {m n : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {ξ : Measure Ω}
    {Z : Ω → Matrix (Occ (m+n)) J ℂ} {d : ℕ → ℝ} {b T B : ℝ}

def chargedRows (ξ : Measure Ω) (Z : Ω → Matrix (Occ (m+n)) J ℂ)
    (d : ℕ → ℝ) (T B : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i ∈ range m, 0 ≤ w i) ∧ ∑ i ∈ range m, w i ≤ B ∧
    ∀ i : Mode m, Integrable (fun ω => radius (across m n (Z ω) i)) (bornMeasure ξ Z) ∧
      (∫ ω, radius (across m n (Z ω) i) ∂bornMeasure ξ Z) ≤ d i.1.val * w i.1.val + T

theorem chargedRows.bound [IsProbabilityMeasure (bornMeasure ξ Z)]
    (h : chargedRows ξ Z d T B) (hz : entrywise Z)
    (hd : ∀ i ∈ range m, 0 ≤ d i ∧ d i ≤ 1) (ht : 0 ≤ T) (hb : 0 < b) :
    (∫ ω, boundary m n b (Z ω) ∂bornMeasure ξ Z) ≤
      2 * graphBound (range m) (exponent b) T B d := by
  obtain ⟨w,hw,hB,hi⟩ := h
  have hf (i : Mode m) (_ : i ∈ univ) := row_int (ξ:=ξ) hz i (exponent_mem hb).1.le
  rw [show (fun ω => boundary m n b (Z ω)) =
      (fun ω => ∑ i, radius (across m n (Z ω) i)^exponent b) from rfl,
    integral_finset_sum _ hf]
  calc
    _ ≤ ∑ i : Mode m, (d i.1.val*w i.1.val+T)^exponent b :=
      sum_le_sum fun i h' => average_power (exponent_mem hb).1.le (exponent_mem hb).2
        (Filter.Eventually.of_forall fun _ => radius_nonneg _) (hi i).1 (hf i h') (hi i).2
    _ = 2 * ∑ i ∈ range m, (d i*w i+T)^exponent b := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_shell (exponent_mem hb).1 (exponent_mem hb).2 ht hd hw hB) (by norm_num)

end Monitoring.Components
end

noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance MeasureTheory Filter Topology Components
variable {m n : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {ξ : Measure Ω}
    {Z : ℕ → Ω → Mat (m+n)} {K : Ω → Mat (m+n)}
    {X : Matrix (Occ (m+n)) J ℂ} {d : ℕ → ℝ} {b T B : ℝ}

theorem converges.graph_rows (h : converges ξ Z K) (hk : entrywise K)
    (hc : ∀ j, Sector.complete ξ (Z j)) (hx : probabilityWeight X = 1)
    (hd : ∀ i ∈ range m, 0 ≤ d i ∧ d i ≤ 1) (ht : 0 ≤ T) (hb : 0 < b)
    (rows : ∀ j, chargedRows ξ (fun ω => Z j ω * X) d T B) :
    (∫ ω, boundary m n b (K ω * X) ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      2 * graphBound (range m) (exponent b) T B d := by
  let f := fun A : Mat (m+n) => boundary m n b (A * X)
  have hnn (A : Mat (m+n)) : 0 ≤ f A :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (radius_nonneg _) _
  have hcap (j : ℕ) :
      Integrable (fun ω => f (Z j ω)) (bornMeasure ξ (fun ω => Z j ω * X)) ∧
      (∫ ω, f (Z j ω) ∂bornMeasure ξ (fun ω => Z j ω * X)) ≤
        2 * graphBound (range m) (exponent b) T B d := by
    letI := (hc j).probability hx
    have hz := (hc j).1.product (constant_entries X)
    exact ⟨boundary_fin hz hb,(rows j).bound hz hd ht hb⟩
  have hn := (integral_nonneg fun ω => hnn (Z 0 ω)).trans (hcap 0).2
  refine (h.born hk (fun j => (hc j).1) X f hnn ?_ ?_ hn hcap).2
  · exact Finset.measurable_sum _ fun i _ =>
      (row_meas (hk.product (constant_entries X)) i).pow_const (exponent b)
  intro A hA
  exact tendsto_finset_sum univ fun i _ =>
    ((across_continuous X i A hA).rpow_const (Or.inr (exponent_mem hb).1.le)).tendsto

end Monitoring.Approximation