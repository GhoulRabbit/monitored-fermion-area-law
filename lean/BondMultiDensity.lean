import BondMultiPhysical

/-! Passing to a density matrix. The cut is the partial trace over
the last n occupation modes. Its eigenvalues are divided by the joint
record weight, with an arbitrary zero-weight version fixed by division. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

open scoped ComplexOrder ENNReal
variable {k : ℕ}

def traceOut (m n : ℕ) (M : Mat (m+n)) : Mat m :=
  Matrix.of fun i j => ∑ b : Occ n, M (merge m n (i,b)) (merge m n (j,b))

omit [NeZero (m+n)] [DecidableEq R] in
theorem traceOut_gram (Y : Matrix (Occ (m+n)) R ℂ) :
    traceOut m n (Y * Yᴴ) = Clip.block m n Y * (Clip.block m n Y)ᴴ := by
  ext i j
  simp only [traceOut,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Clip.block]

def afterRecord (K ρ : Mat k) := K * ρ * Kᴴ

theorem root_input {ρ : Mat k} (hp : ρ.PosSemidef) :
    hp.sqrt * hp.sqrtᴴ = ρ := by
  rw [hp.posSemidef_sqrt.isHermitian.eq,hp.sqrt_mul_self]

theorem root_record (K : Mat k) {ρ : Mat k} (hp : ρ.PosSemidef) :
    afterRecord K ρ = (K * hp.sqrt) * (K * hp.sqrt)ᴴ := by
  rw [afterRecord,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc K hp.sqrt,root_input hp]

omit [NeZero (m+n)] in
theorem positive_reduction (K : Mat (m+n)) {ρ : Mat (m+n)} (hp : ρ.PosSemidef) :
    (traceOut m n (afterRecord K ρ)).PosSemidef := by
  rw [root_record K hp,traceOut_gram]
  exact posSemidef_self_mul_conjTranspose _

def densityEntropy (m n : ℕ) (α : ℝ) (K : Mat (m+n)) {ρ : Mat (m+n)} (hp : ρ.PosSemidef) :=
  spectralRenyi α (fun i => (positive_reduction (m:=m) (n:=n) K hp).1.eigenvalues i /
    (afterRecord K ρ).trace.re)

omit [NeZero (m+n)] in
theorem densityEntropy_eq (K : Mat (m+n)) {ρ : Mat (m+n)} (hp : ρ.PosSemidef) (α : ℝ) :
    densityEntropy m n α K hp = observed m n α K hp.sqrt := by
  have he : traceOut m n (afterRecord K ρ) =
      Clip.block m n (K * hp.sqrt) * (Clip.block m n (K * hp.sqrt))ᴴ := by
    rw [root_record K hp,traceOut_gram]
  have hv : (positive_reduction K hp).1.eigenvalues =
      coefficients (Clip.block m n (K * hp.sqrt)) := by
    have aux {A B : Mat m} (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A = B) :
        ha.1.eigenvalues = hb.1.eigenvalues := by subst B; rfl
    exact aux (positive_reduction (m:=m) (n:=n) K hp)
      (posSemidef_self_mul_conjTranspose (Clip.block m n (K * hp.sqrt))) he
  unfold densityEntropy observed trajectoryEntropy
  simp_rw [hv,block_weight,probabilityWeight,← root_record K hp]

def stateLaw (η : Measure Ω) (K : Ω → Mat k) (ρ : Mat k) :=
  η.withDensity (fun ω => ENNReal.ofReal (afterRecord (K ω) ρ).trace.re)

theorem stateLaw_eq (η : Measure Ω) (K : Ω → Mat k) {ρ : Mat k} (hp : ρ.PosSemidef) :
    stateLaw η K ρ = bornMeasure η (fun ω => K ω * hp.sqrt) := by
  simp only [stateLaw,bornMeasure,probabilityWeight,root_record _ hp]

end Monitoring.Bond
