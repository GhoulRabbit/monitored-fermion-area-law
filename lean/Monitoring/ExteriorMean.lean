import Monitoring.Tilt
import Monitoring.Records

open Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {ι m Ω : Type*} [Fintype ι] [Fintype m] {e : ℝ} {L : ℕ}

theorem tilt_by_degree (a : Finset ι → ℝ) (e : ℝ)
    {n : ℕ} (h : Fintype.card ι ≤ n) :
    tilted a e = ∑ k ∈ range (n+1), (∑ J : Finset ι with J.card = k, a J) * e^k := by
  have within : ∀ J ∈ (univ : Finset (Finset ι)), J.card ∈ range (n+1) := by
    intro J _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ J).trans h))
  unfold tilted
  rw [← sum_fiberwise_of_maps_to (g := fun J => J.card) within]
  apply sum_congr rfl
  intro k _
  rw [sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

theorem tilt_uniform (m : Type*) [Fintype m] (e : ℝ) :
    tilted (fun _ : Finset m => 1) e = (1+e)^Fintype.card m := by
  have r := prod_one_add (f := fun _ : m => e) univ
  simpa [tilted] using r.symm

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Each degree is bounded in physical mean by the number of
    unrotated Majorana words. Recover the full exponential moment
    without any change of physical input state. -/
theorem exterior_mean (q : Ω → Finset ι → ℝ)
    (dim : Fintype.card ι = L) (m : Type*) [Fintype m]
    (dim' : Fintype.card m = 2*L) (he : 0 ≤ e)
    (fin : ∀ J, Integrable (fun ω => q ω J) P)
    (degree : ∀ k ≤ 2*L,
       (∫ ω, ∑ J : Finset ι with J.card = k, q ω J ∂P) ≤
       ∑ I : Finset m with I.card = k, (1:ℝ)) :
    (∫ ω, tilted (q ω) e ∂P) ≤ (1+e)^(2*L) := by
  let g := fun J => ∫ ω, q ω J ∂P
  have integr : ∀ J ∈ (univ : Finset (Finset ι)),
      Integrable (fun ω => q ω J * e^J.card) P := fun J _ => (fin J).mul_const _
  have ex : (∫ ω, tilted (q ω) e ∂P) = tilted g e := by
    unfold tilted g
    rw [integral_finset_sum _ integr]
    exact sum_congr rfl (fun _ _ => integral_mul_const _ _)
  rw [ex, ← dim', ← tilt_uniform m, tilt_by_degree g e (n:=2*L) (by omega),
    tilt_by_degree _ e dim'.le]
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg he _)
  have b := degree k (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [integral_finset_sum _ (fun J _ => fin J)] at b
  exact b
end Monitoring
