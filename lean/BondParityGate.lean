import BondParityGrade
import BondParityBlock

/-! Verification of sitewise covariance for tilted quadratic factors,
products, spectator extension, and the two choices of second factor. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Function
open scoped Kronecker ComplexConjugate
variable {D I Ω Λ : Type*} [Fintype D] [DecidableEq D]
    {p : D → Bool} {v : I → Bool}
    {K : (I → ℂ) → Ω → Operator D} {L : (I → ℂ) → Λ → Operator D}
    {A : Operator D} {e : I}

theorem grade_exp (p : D → Bool) (A : Operator D) :
    grade p (NormedSpace.exp ℂ A) = NormedSpace.exp ℂ (grade p A) := by
  let U : (Operator D)ˣ := ⟨parityUnit p,parityUnit p,squareParity p,squareParity p⟩
  exact (Matrix.exp_units_conj ℂ U A).symm

theorem Flip.rotation (h : grade p A = character (v e) • A) (w : Ω → ℂ) :
    Flip p v (fun y ω => NormedSpace.exp ℂ ((-Complex.I * y e * w ω) • A)) := by
  intro y ω
  dsimp only
  rw [grade_exp,map_smul,h,smul_smul,toggled]
  congr 2
  ring

theorem Flip.fixed {F : Ω → Operator D} (h : ∀ ω, grade p (F ω) = F ω) :
    Flip p v (fun _ => F) := fun _ ω => (h ω).symm

theorem Flip.fresh (hk : Flip p v K) (hl : Flip p v L) :
    Flip p v (fun y x => L y x.2 * K y x.1 : (I → ℂ) → Ω × Λ → Operator D) := by
  intro y ω
  dsimp only
  rw [grade_mul,hk _ _,hl _ _]

theorem Flip.pull (hk : Flip p v K) (f : Λ → Ω) :
    Flip p v (fun y x => K y (f x)) := fun y x => hk y (f x)

theorem Flip.transpose (hk : Flip p v K) :
    Flip p v (fun y x => (K y x)ᵀ) := by
  intro y ω
  dsimp only
  rw [hk _ _]
  change (parityUnit p * K y ω * parityUnit p)ᵀ =
    parityUnit p * (K y ω)ᵀ * parityUnit p
  rw [transpose_mul,transpose_mul,show (parityUnit p)ᵀ = parityUnit p from
    diagonal_transpose _,Matrix.mul_assoc]

theorem mirror_toggled (v : I → Bool) (y : I → ℂ) :
    mirror (toggled v y) = toggled v (mirror y) := by
  funext i
  cases h : v i <;> simp [toggled,mirror,character,h]

theorem Flip.reflected (hk : Flip p v K) :
    Flip p v (fun y x => (K (mirror y) x)ᴴ) := by
  intro y ω
  dsimp only
  rw [mirror_toggled,hk _ _]
  change (parityUnit p * K (mirror y) ω * parityUnit p)ᴴ =
    parityUnit p * (K (mirror y) ω)ᴴ * parityUnit p
  rw [conjTranspose_mul,conjTranspose_mul,selfParity,Matrix.mul_assoc]

theorem Flip.spectator (hk : Flip p v K) (J : Type*) [DecidableEq J] [Fintype J] :
    Flip (fun a : D × J => p a.1) v (fun y ω => amp J (K y ω)) := by
  intro y ω
  dsimp only
  rw [hk _ _]
  ext i j
  simp only [amp,grade,LinearMap.coe_mk,AddHom.coe_mk,parityUnit,
    diagonal_mul,mul_diagonal,kronecker_apply,kroneckerMap,of_apply]
  ring

end Monitoring.Bond