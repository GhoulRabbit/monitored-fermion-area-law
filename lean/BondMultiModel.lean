import BondMultiDevice

/-! Each physical channel simultaneously supplies the switched
finite product and its spectral identification at the actual value.
The interval averaging identity is derived before diagonalization. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {P : J → Device ends} {h ν g : ℝ}

namespace Device

omit [DecidableEq I] in
theorem same (X : Device ends) (u v z : ℝ) :
    (X.channel u v).action (v-u) 1 z = X.spec.pulse u v z := by
  cases X with
  | read i γ φ hg =>
    simp only [channel,Pulse.action,zero_mul,spec]
    exact (detection_action i hg φ u v z).symm
  | site i E =>
    exact (potential_action i _ _ (avg_bound E.left) (avg_bound E.right) u v z).symm
  | drift e H =>
    simp only [channel,Pulse.action,spec,Field.spec,spin,Pi.one_apply,one_smul,
      EdgeTerms.merge,spectralPath_drift]
  | noise e H =>
    simp only [channel,Pulse.action,spec,Field.spec,spin,Pi.one_apply,one_smul,
      EdgeTerms.merge,spectralPath_noise]

omit [DecidableEq I] in
theorem consistent (X : Device ends) (u v w : ℝ) :
    (w-u) • X.spec.matrix u w =
    (v-u) • X.spec.matrix u v + (w-v) • X.spec.matrix v w := by
  cases X with
  | read i γ φ hg =>
    simp only [spec,detection,Channel.matrix,← add_smul]
    rw [show (v-u)+(w-v)=w-u by ring]
  | site i E =>
    simp only [spec,Energy.spec,potential_matrix]
    ext s t
    by_cases h : s = t
    · subst t
      by_cases hi : i ∈ s
      · simpa [siteEnergy,twoValues,hi,Complex.real_smul] using
          congrArg Complex.ofReal (avg_additive E.ib u v w)
      simpa [siteEnergy,twoValues,hi,Complex.real_smul] using
        congrArg Complex.ofReal (avg_additive E.ia u v w)
    simp [siteEnergy,twoValues,diagonal_apply,h]
  | drift e H =>
    simp only [spec,Field.matrix]
    exact mean_additive H.terms.total_int u v w
  | noise e H =>
    simp only [spec,Field.matrix]
    exact mean_additive H.terms.total_int u v w

end Device

omit [DecidableEq I] [Fintype J] in
theorem devices_implement (P : J → Device ends) :
    Implements (fun j => (P j).channel) (fun j => (P j).spec) :=
  fun j u v _ z => (P j).same u v z

omit [DecidableEq I] [Fintype J] in
theorem devices_averaged (P : J → Device ends) :
    Averaged (fun j => (P j).spec) :=
  fun j u v _ => (P j).consistent u (mid u v) v

end Monitoring.Bond
