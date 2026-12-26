import BondParityRule
import RecordParity

/-! Covariance under local parity on the actual matrix kernel.
The two applications below differ only by adjoint versus transpose. -/
noncomputable section
namespace Monitoring.Bond
open Matrix
variable {D I Ω : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
    {p : D → Bool} {v : I → Bool}
    {K L : (I → ℂ) → Ω → Operator D}

omit [DecidableEq I] [Fintype D] in
theorem selfParity (p : D → Bool) : (parityUnit p)ᴴ = parityUnit p := by
  rw [parityUnit,diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  cases h : p i <;> simp [Pi.star_apply,h]

omit [DecidableEq I] in
theorem squareParity (p : D → Bool) : parityUnit p * parityUnit p = 1 := by
  simpa [selfParity] using parity_iso p

def grade (p : D → Bool) : Operator D →ₗ[ℂ] Operator D where
  toFun X := parityUnit p * X * parityUnit p
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def project (p : D → Bool) (b : Bool) : Operator D →ₗ[ℂ] Operator D where
  toFun X := parityBlock p b X
  map_add' _ _ := by ext i j; simp [parityBlock]; split <;> simp
  map_smul' _ _ := by ext i j; simp [parityBlock]

omit [DecidableEq I] in
theorem grade_sq (p : D → Bool) (X : Operator D) : grade p (grade p X) = X := by
  change parityUnit p * (parityUnit p * X * parityUnit p) * parityUnit p = X
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,squareParity,one_mul,Matrix.mul_assoc,squareParity,mul_one]

omit [DecidableEq I] in
theorem project_formula (p : D → Bool) (b : Bool) (X : Operator D) :
    project p b X = ((1/2:ℝ):ℂ) • (X + character b • grade p X) := by
  change parityBlock p b X = _
  rw [parity_halves]
  cases b <;> simp [character,grade,sub_eq_add_neg]

omit [DecidableEq I] in
theorem projected_grade (p : D → Bool) (b : Bool) (X : Operator D) :
    project p b (grade p X) = character b • project p b X := by
  rw [project_formula,grade_sq,project_formula]
  ext i j
  cases b <;> simp [character] <;> ring

omit [DecidableEq I] in
theorem grade_projected (p : D → Bool) (b : Bool) (X : Operator D) :
    grade p (project p b X) = character b • project p b X := by
  rw [project_formula,map_smul,map_add,map_smul,grade_sq]
  ext i j
  cases b <;> simp [character] <;> ring

def Flip (p : D → Bool) (v : I → Bool)
    (K : (I → ℂ) → Ω → Operator D) : Prop :=
  ∀ y ω, K (toggled v y) ω = grade p (K y ω)

omit [DecidableEq I] in
theorem grade_mul (p : D → Bool) (X Y : Operator D) :
    grade p (X * Y) = grade p X * grade p Y := by
  change parityUnit p * (X * Y) * parityUnit p =
    parityUnit p * X * parityUnit p * (parityUnit p * Y * parityUnit p)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (parityUnit p) (parityUnit p),squareParity,one_mul]

omit [DecidableEq I] in
theorem Flip.pair (hk : Flip p v K) (hl : Flip p v L) (b : Bool) (X : Operator D) :
    Covariant (grade p) v (fun y ω => K y ω * project p b X * L y ω) (character b) := by
  intro y ω
  rw [grade_mul,grade_mul,grade_projected,Matrix.mul_smul,Matrix.smul_mul,← hk y ω,← hl y ω]

theorem Flip.selection (hk : Flip p v K) (hl : Flip p v L) (b c : Bool) (X : Operator D)
    {l : List I} (hd : l.Nodup) (s : Finset I) {ω : Ω}
    (hne : project p c (byParity s l
      (fun y ω => K y ω * project p b X * L y ω) 0 ω) ≠ 0) :
    character c = character b * signOf v s l :=
  (hk.pair hl b X).selection s hd ω _ (projected_grade p c) hne

end Monitoring.Bond