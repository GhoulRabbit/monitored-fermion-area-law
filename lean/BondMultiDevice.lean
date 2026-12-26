import BondMultiCurve

/-! Physical on-site potentials, continuous readouts and Hermitian
bond coefficients before averaging. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k} {B : ℝ}

namespace Field
variable {e : I} (H : Field ends e)

omit [DecidableEq I] in
theorem nn (t : ℝ) : 0 ≤ H.b t := (H.bounded t).1

omit [DecidableEq I] in
theorem int (u v : ℝ) : IntervalIntegrable H.b volume u v :=
  interval_bounded H.measurable.aestronglyMeasurable
    (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (H.nn t)]; exact H.uniform t) u v

omit [DecidableEq I] in
theorem sq_int (u v : ℝ) : IntervalIntegrable (fun t => H.b t ^ 2) volume u v :=
  interval_bounded (H.measurable.pow_const 2).aestronglyMeasurable
    (B:=H.ceiling^2) (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (H.nn t) (H.uniform t) _) u v

omit [DecidableEq I] in
theorem cap (t : ℝ) : normCap (H.terms.total t) H.ceiling := by
  refine ⟨(H.nn t).trans (H.uniform t),fun x => ?_⟩
  exact ((H.bounded t).2 x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (H.nn t) (H.uniform t) _) (mass_zero_le _))

def spec (w : ℂ) (a : ℝ) : Channel k :=
  spectralPath (mean H.terms.total) (mean_hermitian H.hermitian)
    (mean_cap H.terms.total_int H.cap) w a

omit [DecidableEq I] in
theorem matrix (w : ℂ) (a u v : ℝ) : (H.spec w a).matrix u v = mean H.terms.total u v :=
  spectralPath_matrix _ (mean_hermitian H.hermitian) (mean_cap H.terms.total_int H.cap) _ _ _ _

end Field

structure Energy where
  a : ℝ → ℝ
  b : ℝ → ℝ
  bound : ℝ
  ma : Measurable a
  mb : Measurable b
  left : ∀ t, |a t| ≤ bound
  right : ∀ t, |b t| ≤ bound

namespace Energy
variable (H : Energy)

theorem ia (u v : ℝ) : IntervalIntegrable H.a volume u v :=
  interval_bounded H.ma.aestronglyMeasurable H.left u v

theorem ib (u v : ℝ) : IntervalIntegrable H.b volume u v :=
  interval_bounded H.mb.aestronglyMeasurable H.right u v

def spec (i : Fin k) : Channel k :=
  potential i (avg H.a) (avg H.b) (avg_bound H.left) (avg_bound H.right)

end Energy

inductive Device (ends : I → Occ k)
  | read (i : Fin k) (γ φ : ℝ) (hg : 0 ≤ γ)
  | site (i : Fin k) (E : Energy)
  | drift (e : I) (H : Field ends e)
  | noise (e : I) (H : Field ends e)

namespace Device

def channel : Device ends → ℝ → ℝ → Pulse I k
  | .read i γ φ _,_,_ => .detector i γ φ 0 0
  | .site i E,u,v => .detector i 0 0 (-avg E.a u v) (-avg E.b u v)
  | .drift e H,u,v =>
    .drift e (H.terms.localMean u v) (H.terms.crossMean u v) (avg H.b u v)
  | .noise e H,u,v =>
    .noise e (H.terms.localMean u v) (H.terms.crossMean u v) (avg H.b u v)

def spec : Device ends → Channel k
  | .read i γ φ _ => detection i γ φ
  | .site i E => E.spec i
  | .drift _ H => H.spec 0 1
  | .noise _ H => H.spec (-Complex.I) 0

def driftRate : Device ends → I → ℝ → ℝ
  | .drift e H,i,t => if e = i then H.b t else 0
  | _ ,_,_ => 0

def noiseRate : Device ends → I → ℝ → ℝ
  | .noise e H,i,t => if e = i then H.b t ^ 2 else 0
  | _ ,_,_ => 0

def readRate : Device ends → Fin k → ℝ
  | .read i γ φ _ => atom i (γ*Real.cos φ^2/2)
  | _ => 0

end Device

structure Bounds (F : J → Device ends) (h ν g : ℝ) : Prop where
  drift : ∀ e t, ∑ j, (F j).driftRate e t ≤ h
  noise : ∀ e t, ∑ j, (F j).noiseRate e t ≤ ν
  read : ∀ i, g ≤ ∑ j, (F j).readRate i

end Monitoring.Bond
