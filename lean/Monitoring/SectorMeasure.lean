import Monitoring.ClipRecords
import Monitoring.HistoryMoment

/-! Integrating a nonnegative cost with a record-dependent change of frame.
The inequality is imposed under the reference law, so null output records
need no positivity assumption. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
open scoped ENNReal ComplexOrder
variable {k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}

theorem matrix_entries {P : Ω → Oriented k} (hp : Measurable P) :
    entrywise (fun ω => matrixOf (P ω)) := by
  intro i j
  exact ((continuous_apply j).comp (continuous_apply i)).measurable.comp
    ((continuous_subtype_val.measurable.comp hp).fst)

theorem broad_measurable (hk : entrywise K) (hs : Measurable s) (ht : Measurable t)
    (X : Matrix (Occ k) E ℂ) (I : Occ k) :
    Measurable (fun ω => broad (t ω) (s ω) X (K ω) I) := by
  have hh := (matrix_entries ht.snd.fst).adjoint.product (constant_entries X)
  have h : Measurable (fun ω => probabilities (t ω).2.1 X I) :=
    Finset.measurable_sum _ fun j _ => (hh I j).norm.pow_const 2
  exact ((hs.pow_const 2).mul h).div (measurable_weight (hk.product (constant_entries X)))

theorem under_born {M : Ω → Matrix (Occ k) E ℂ}
    (hm : entrywise M) {f g : Ω → ℝ} (hf : Measurable f)
    (hn : ∀ ω, 0 ≤ f ω) (hg : Integrable g ξ)
    (hle : ∀ᵐ ω ∂ξ, probabilityWeight (M ω) * f ω ≤ g ω) :
    Integrable f (bornMeasure ξ M) ∧ (∫ ω, f ω ∂bornMeasure ξ M) ≤ ∫ ω, g ω ∂ξ := by
  have hw := measurable_weight hm
  have hd : ∀ᵐ ω ∂ξ, ENNReal.ofReal (probabilityWeight (M ω)) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun ω => probabilityWeight (M ω) * f ω) ξ := by
    apply hg.mono' (hw.mul hf).aestronglyMeasurable
    filter_upwards [hle] with ω h
    rwa [Real.norm_of_nonneg (mul_nonneg (Monitoring.weight_nn _) (hn ω))]
  unfold bornMeasure
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hd,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hd]
  simp only [ENNReal.toReal_ofReal (Monitoring.weight_nn _),smul_eq_mul]
  exact ⟨hi,integral_mono_ae hi hg hle⟩

theorem bound_matrix (hk : recordedBound ξ K 1) (X : Matrix (Occ k) E ℂ) :
    Integrable (fun ω => probabilityWeight (K ω * X)) ξ ∧
    (∫ ω, probabilityWeight (K ω * X) ∂ξ) ≤ probabilityWeight X := by
  have h := hk.2 (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X)
  have he : mass K (X * Xᴴ) = fun ω => probabilityWeight (K ω * X) := by
    funext ω
    simp only [mass,probabilityWeight,conjTranspose_mul,Matrix.mul_assoc]
  rw [he,one_mul] at h
  exact h

end Monitoring.Sector
