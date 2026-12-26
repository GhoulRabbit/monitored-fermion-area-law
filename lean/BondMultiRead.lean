import BondMultiDevice
import BondMultiCurveMeas

/-! Bounded measurable coefficient functions suffice for joint
measurability of the raw dyadic products. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {P : J → Device ends} {h ν g : ℝ}

theorem site_measurable (i : Fin k) (γ φ : ℝ)
    {f g : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    entrywise (fun x : ℝ × ℝ × ℝ =>
      twoValues i (localAmplitude γ (x.2.1-x.1) φ x.2.2 (f x*(x.2.1-x.1)) (-1))
        (localAmplitude γ (x.2.1-x.1) φ x.2.2 (g x*(x.2.1-x.1)) 1)) := by
  apply twoValues_entries <;> unfold localAmplitude <;> fun_prop

omit [DecidableEq I] in
theorem Device.meas (X : Device ends) (y : I → ℂ) :
    entrywise (fun x : ℝ × ℝ × ℝ => (X.channel x.1 x.2.1).action (x.2.1-x.1) y x.2.2) := by
  cases X with
  | read i γ φ hg =>
    exact site_measurable i γ φ (f:=fun _ => 0) (g:=fun _ => 0) measurable_const measurable_const
  | site i E =>
    have hu : Measurable (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact site_measurable i 0 0 ((avg_measurable E.ia).comp hu).neg
      ((avg_measurable E.ib).comp hu).neg
  | drift e H =>
    exact H.terms.spin_measurable (r:=fun p => p.2.1-p.1)
      ((measurable_fst.comp measurable_snd).sub measurable_fst) (y e)
  | noise e H =>
    exact H.terms.spin_measurable (r:=fun p => p.2.2)
      (measurable_snd.comp measurable_snd) (y e)

omit [DecidableEq I] [Fintype J] in
theorem devices_readable (P : J → Device ends) : Readable (fun j => (P j).channel) :=
  fun j => (P j).meas

end Monitoring.Bond
