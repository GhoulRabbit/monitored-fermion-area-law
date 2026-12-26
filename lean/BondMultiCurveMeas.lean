import BondMultiCurve

/-! Joint parameter measurability via entries, avoiding any
selection of measurable eigenvectors. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k} {B : ℝ}

open Approximation
variable {Ω : Type} [MeasurableSpace Ω]

attribute [local instance] Matrix.linftyOpSemiNormedRing Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

theorem exp_entries {M : Ω → Mat k} (hm : entrywise M) :
    entrywise (fun ω => NormedSpace.exp ℂ (M ω)) := by
  intro i j
  have h : Continuous (fun z : RecordRows k => NormedSpace.exp ℂ (Matrix.of z) i j) := by
    let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact L.continuous.comp (NormedSpace.exp_continuous.comp lift_continuous)
  exact h.measurable.comp (row_measurable hm)

theorem spin_entries {D A : Ω → Mat k} (hd : entrywise D) (ha : entrywise A)
    {r : Ω → ℝ} (hr : Measurable r) (z : ℂ) :
    entrywise (fun p => spin (D p) (A p) z (r p)) := by
  apply exp_entries
  intro i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr)).mul
    ((hd i j).add (measurable_const.mul (ha i j)))

theorem mean_arg (M : ℝ → Mat k) (hi : locInt M) :
    entrywise (fun p : ℝ × ℝ × ℝ => Refine.mean M p.1 p.2.1) := by
  have hu : Measurable (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  intro i j
  have hx := (mean_measurable (F:=M) hi i j).comp hu
  exact hx

theorem sub_arg {A B : Ω → Mat k} (ha : entrywise A) (hb : entrywise B) :
    entrywise (fun x => A x - B x) := by
  intro i j
  simp only [Matrix.sub_apply]
  exact (ha i j).sub (hb i j)

omit [DecidableEq I] in
theorem EdgeTerms.spin_measurable {e : I} (E : EdgeTerms ends e)
    {r : ℝ × ℝ × ℝ → ℝ} (hr : Measurable r) (z : ℂ) :
    entrywise (fun p : ℝ × ℝ × ℝ =>
      spin (E.localMean p.1 p.2.1) (E.crossMean p.1 p.2.1) z (r p)) := by
  have hd := mean_arg E.onsite E.onsite_int
  have ha := sub_arg (mean_arg E.total E.total_int) hd
  unfold EdgeTerms.crossMean EdgeTerms.localMean
  exact spin_entries hd ha hr z

theorem twoValues_entries (i : Fin k) {f g : Ω → ℂ} (hf : Measurable f) (hg : Measurable g) :
    entrywise (fun ω => twoValues i (f ω) (g ω)) := by
  intro s t
  by_cases h : s = t
  · subst t
    by_cases hi : i ∈ s
    · simpa [twoValues,hi] using hg
    simpa [twoValues,hi] using hf
  simp [twoValues,diagonal_apply,h]

end Monitoring.Bond
