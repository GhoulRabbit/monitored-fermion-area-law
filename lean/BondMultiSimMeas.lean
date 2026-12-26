import BondMultiEulerMatrix
import RefineSim

/-! The affine Euler products as global measurable functions, also on ties
and on the empty clock history. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {ends : I → Occ k} {P : J → Device ends} {D : J → Channel k}
    {W : ℝ → Ω → ℝ} {h ν g T a μ : ℝ}


def simRecord (P : J → Device ends) (W : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ)
    (v : Sample k J Ω) :=
  Refine.simTrajectory (fun j => (P j).spec) (watch W) label T (rings T v.1) n v

set_option maxHeartbeats 600000 in
omit [DecidableEq I] in
theorem simDyadic_entries (P : J → Device ends) (hw : Joint W)
    (n : ℕ) {u v : Sample k J Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    entrywise (fun p => simDyadic (fun j => (P j).spec) (watch W) n (u p) (v p) p) := by
  induction n generalizing u v with
  | zero =>
    simp only [simDyadic,simSlice]
    have hc (i : J) : entrywise (fun p => (P i).spec.euler (u p) (v p)
        (watch W i (v p) p - watch W i (u p) p)) := by
      have H : Measurable (fun p : Sample k J Ω => p.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have h1 : Measurable (fun p : Sample k J Ω => watch W i (u p) p) :=
        Measurable.comp hw (hu.prodMk H)
      have h2 : Measurable (fun p : Sample k J Ω => watch W i (v p) p) :=
        Measurable.comp hw (hv.prodMk H)
      have h := (P i).euler_meas.precompose (hu.prodMk (hv.prodMk (h2.sub h1)))
      exact h
    intro a b
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.sub_apply]
    apply measurable_const.add
    apply Finset.measurable_sum
    intro i _
    exact (hc i a b).sub measurable_const
  | succ n ih =>
    have hm : Measurable (fun p => mid (u p) (v p)) := by unfold mid; fun_prop
    exact (ih hm hv).product (ih hu hm)

omit [DecidableEq I] in
theorem simRun_entries (P : J → Device ends) (hw : Joint W)
    (n : ℕ) (T : ℝ) (l : List (Tick k)) (q : ℕ) {u : Sample k J Ω → ℝ}
    (hu : Measurable u) :
    entrywise (fun p => simRun (fun j => (P j).spec) (watch W) label n T q (u p)
      (l.map (timed T p.1)) p) := by
  induction l generalizing u q with
  | nil => exact simDyadic_entries P hw n hu measurable_const
  | cons b l ih =>
    have hb : Measurable (fun p : Sample k J Ω => tickTime T p.1 b) :=
      (tick_measurable T b).comp measurable_fst
    have hl : Measurable (@label k J Ω q) := (measurable_pi_apply q).comp
      (measurable_snd.comp measurable_snd)
    have hj : entrywise (fun p : Sample k J Ω => jump b.1 (label q p)) :=
      (jump_complete b.1).1.precompose hl
    exact (ih (q+1) hb).product (hj.product (simDyadic_entries P hw n hu hb))

omit [DecidableEq I] in
theorem simRecord_entries (P : J → Device ends) (hw : Joint W)
    (T : ℝ) (n : ℕ) : entrywise (simRecord P W T n) := by
  have hl : Selects (fun v : Sample k J Ω => orderedTicks T v.1) :=
    fun l => measurable_fst (orderedTicks_selects T k l)
  intro i j
  exact hl.meas (g:=fun l p => simRun (fun j => (P j).spec) (watch W) label n T 0 0
    (l.map (timed T p.1)) p i j) (fun l =>
      simRun_entries P hw n T l 0 measurable_const i j)

end Monitoring.Bond
