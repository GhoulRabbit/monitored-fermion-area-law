import BondMultiRead
import RefineEuler

/-! The basis-free affine Euler step and its joint measurability.
Even at repeated eigenvalues no measurable choice of eigenframes is needed. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}
open Bond ProbabilityTheory

theorem rotate_sum (U : Mat k) (c d : Occ k → ℂ) :
    Bond.rotate U c + Bond.rotate U d = Bond.rotate U (fun i => c i + d i) := by
  ext i j
  simp only [add_apply,rotate_entry,mul_add,add_mul,Finset.sum_add_distrib]

theorem Channel.euler_matrix (D : Channel k) (u v z : ℝ) :
    D.euler u v z = 1 +
      ((-(Complex.normSq D.w : ℂ)/2)*((v-u:ℝ):ℂ)) • (D.matrix u v * D.matrix u v) +
      (-Complex.I * D.a * ((v-u:ℝ):ℂ) + D.w * (z:ℂ)) • D.matrix u v := by
  let S := D.coeff u v
  have h1 : Bond.rotate S.U (fun _ => 1) = 1 := by
    rw [Bond.rotate,diagonal_one,Matrix.mul_one,S.right]
  rw [← h1,Channel.matrix,generator,rotate_mul S.left,
    rotate_scale,rotate_scale,rotate_sum,rotate_sum]
  apply congrArg (Bond.rotate S.U)
  funext i
  unfold itoValue itoDrift
  ring

end Monitoring.Refine

namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {P : J → Device ends}

omit [DecidableEq I] in
theorem Device.matrix_meas (X : Device ends) :
    entrywise (fun x : ℝ × ℝ × ℝ => X.spec.matrix x.1 x.2.1) := by
  cases X with
  | read i γ φ hg => exact constant_entries (Ω:=ℝ × ℝ × ℝ) ((detection i γ φ).matrix 0 0)
  | site i E =>
    have hu : Measurable (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    simp only [Device.spec,Energy.spec,potential_matrix,siteEnergy]
    exact twoValues_entries i (Complex.continuous_ofReal.measurable.comp ((avg_measurable E.ia).comp hu))
      (Complex.continuous_ofReal.measurable.comp ((avg_measurable E.ib).comp hu))
  | drift e H =>
    simp only [Device.spec,Field.matrix]
    exact mean_arg H.terms.total H.terms.total_int
  | noise e H =>
    simp only [Device.spec,Field.matrix]
    exact mean_arg H.terms.total H.terms.total_int

omit [DecidableEq I] in
theorem Device.euler_meas (X : Device ends) :
    entrywise (fun x : ℝ × ℝ × ℝ => X.spec.euler x.1 x.2.1 x.2.2) := by
  intro i j
  simp only [Channel.euler_matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hm := X.matrix_meas
  have h1 := hm i j
  have h2 := (hm.product hm) i j
  apply Measurable.add
  · apply measurable_const.add
    apply Measurable.mul _ h2
    fun_prop
  apply Measurable.mul _ h1
  fun_prop

end Monitoring.Bond
