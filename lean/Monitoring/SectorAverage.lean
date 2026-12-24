import Monitoring.SectorMeasure
import Monitoring.SectorBound

/-! The exterior estimate in the probability law of the input state.
An input-dependent bound suffices for each fixed word. No union bound
over possible orthogonal frames is needed. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
variable {k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ}

def total (d : ℕ) (t : Data k) (s : ℝ) (X : Matrix (Occ k) E ℂ) (K : Mat k) :=
  ∑ I : Occ k with I.card = d, broad t s X K I

theorem total_nn (d : ℕ) (t : Data k) (s : ℝ) (X : Matrix (Occ k) E ℂ) (K : Mat k) :
    0 ≤ total d t s X K :=
  sum_nonneg fun _ _ => broad_nn _ _ _ _ _

theorem sector_average (hk : recordedBound ξ K 1) (hs : Measurable s) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1) (d : ℕ) :
    Integrable (fun ω => total d (t ω) (s ω) X (K ω))
      (bornMeasure ξ (fun ω => K ω * X)) ∧
    (∫ ω, total d (t ω) (s ω) X (K ω) ∂bornMeasure ξ (fun ω => K ω * X))
      ≤ ∑ J : Index k with J.card = d, (1:ℝ) := by
  let a := univ.filter (fun J : Index k => J.card = d)
  let G := fun J : Index k => fun ω => probabilityWeight (K ω * word J * X)
  have cost (J : Index k) : Integrable (G J) ξ ∧ (∫ ω, G J ω ∂ξ) ≤ 1 := by
    have h := bound_matrix hk (word J * X)
    rw [multiply_weight (word_unit J),hx] at h
    simpa only [G,Matrix.mul_assoc] using h
  have hi : Integrable (fun ω => ∑ J ∈ a, G J ω) ξ :=
    integrable_finset_sum _ fun J _ => (cost J).1
  have hv : (∫ ω, ∑ J ∈ a, G J ω ∂ξ) ≤ ∑ _J ∈ a, (1:ℝ) := by
    rw [integral_finset_sum _ fun J _ => (cost J).1]
    exact sum_le_sum fun J _ => (cost J).2
  have hm : Measurable (fun ω => total d (t ω) (s ω) X (K ω)) :=
    Finset.measurable_sum _ fun I _ => broad_measurable hk.1 hs ht X I
  have h := under_born (hk.1.product (constant_entries X)) hm
    (fun _ => total_nn _ _ _ _ _) hi (eq.mono fun _ he => cost_degree he X d)
  exact ⟨h.1,h.2.trans hv⟩

theorem sector_integrable (hk : recordedBound ξ K 1) (hs : Measurable s)
    (ht : Measurable t) (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1) (I : Occ k) :
    Integrable (fun ω => broad (t ω) (s ω) X (K ω) I)
      (bornMeasure ξ (fun ω => K ω * X)) := by
  apply (sector_average hk hs ht eq hx I.card).1.mono'
    (broad_measurable hk.1 hs ht X I).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (broad_nn _ _ _ _ _)]
  exact single_le_sum (f := broad (t ω) (s ω) X (K ω))
    (fun _ _ => broad_nn _ _ _ _ _) (mem_filter.mpr ⟨mem_univ I,rfl⟩)

end Monitoring.Sector
