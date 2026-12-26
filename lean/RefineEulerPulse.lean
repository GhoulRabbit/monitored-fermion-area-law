import RefineRotateEuler
import RefineAlmostWord

/-! # Single-channel Itô consistency with the exact physical pulse. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

theorem ito_entry (U : Mat k) (b : Occ k → ℝ) (w : ℂ) (a t : ℝ) :
    entrywise (fun x => itoPulse U b w a t (whiteStep t x)) := by
  intro i j
  apply Continuous.measurable
  simp only [itoPulse,rotate_entry,itoValue,whiteStep]
  fun_prop

theorem ito_estimate {t B : ℝ} (ht : 0 ≤ t) (P : Spectrum k B) (w : ℂ) (a : ℝ) :
    AlmostPaired white (spectral P.U t w a P.value)
      (fun x => itoPulse P.U P.value w a t (whiteStep t x))
      (4 * (rate w a B * B)^2 * t^2) := by
  let d := fun x i => itoValue w a (P.value i) t (whiteStep t x)
  let b := fun x i => response w a (P.value i) t x
  have hp := rotate_mixed_estimate (d:=d) (b:=d) P.left P.right
    (fun i => (ito_square ht w a (P.value i)).1)
    (fun i => (affine_near ht w a (P.bound i)).2)
  have hq := rotate_mixed_estimate (d:=d) (b:=b) P.left P.right
    (fun i => (ito_mixed ht w a (P.value i)).1)
    (fun i => (affine_near ht w a (P.bound i)).1)
  have hm := ito_entry P.U P.value w a t
  refine ⟨spectral_complete P.left P.right ht w a P.value,hm,
    square_from_self hm (fun j => (hp j j).1),fun i j => ?_,fun i j => (hp i j).2⟩
  rw [reverse_gram]
  exact (hq j i).2


end Monitoring.Refine
