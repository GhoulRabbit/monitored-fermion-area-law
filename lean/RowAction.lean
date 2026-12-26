import RowLayer

/-! The unit spectator can be removed isometrically. A two-point
Majorana trace reads only the sector of its two physical endpoints. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector Components MeasureTheory
open scoped Classical ComplexOrder symmDiff
variable {k : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

def attach (k : ℕ) : Occ k ≃ (Occ k × Unit) :=
  ⟨fun i => (i, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩

def drop (X : Twin k Unit) : Mat k := X.submatrix (attach k) (attach k)

def density (Y : Matrix (Occ k) J ℂ) : Twin k Unit :=
  (Y * Yᴴ).submatrix (attach k).symm (attach k).symm

omit [Fintype J] [MeasurableSpace Ω] in
theorem norm_relabel {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (X : Operator D) (e : E ≃ D) : schmidtSum (X.submatrix e e) = schmidtSum X := by
  have he : X.submatrix e e = (((X.submatrix id e)ᵀ).submatrix id e)ᵀ := rfl
  rw [he, schmidt_transpose, schmidt_columns, schmidt_transpose, schmidt_columns]

omit [Fintype J] [MeasurableSpace Ω] in
theorem norm_drop (X : Twin k Unit) : schmidtSum (drop X) = schmidtSum X :=
  norm_relabel X (attach k)

omit [MeasurableSpace Ω] in
theorem norm_density (Y : Matrix (Occ k) J ℂ) :
    schmidtSum (density Y) = probabilityWeight Y := by
  have he : leftRoot (Y * Yᴴ) = Y * Yᴴ := by
    symm
    apply (posSemidef_self_mul_conjTranspose Y).eq_sqrt_of_sq_eq
      (posSemidef_self_mul_conjTranspose _)
    rw [pow_two, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [density, norm_relabel, schmidtSum, he, probabilityWeight]

omit [Fintype J] [MeasurableSpace Ω] in
theorem drop_mul (X Y : Twin k Unit) : drop (X * Y) = drop X * drop Y := by
  rw [drop, drop, drop, submatrix_mul_equiv]

omit [Fintype J] [MeasurableSpace Ω] in
theorem drop_lift (K : Mat k) : drop (onFirst Unit K) = K := by
  ext i j
  simp [drop, onFirst, attach]

omit [MeasurableSpace Ω] in
theorem density_action (K : Mat k) (Y : Matrix (Occ k) J ℂ) :
    (K * Y) * (K * Y)ᴴ = drop (applyTwin (pair K K) (density Y)) := by
  rw [apply_pair, drop_mul, drop_mul, drop_lift]
  have ht : drop (onFirst Unit K)ᴴ = Kᴴ := congrArg Matrix.conjTranspose (drop_lift K)
  rw [ht, show drop (density Y) = Y * Yᴴ from rfl, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype J] in
theorem drop_price {ξ : Measure Ω} {X : Ω → Twin k Unit} {b : ℝ}
    (hp : recordPrice ξ X b) : recordPrice ξ (fun ω => drop (X ω)) b := by
  refine ⟨fun i j => hp.1 _ _, ?_⟩
  simpa only [norm_drop] using hp.2

omit [Fintype J] [MeasurableSpace Ω] in
theorem drop_sector (s : Occ k) (X : Twin k Unit) (i j : Occ k) :
    drop (applyTwin (sector Unit s) X) i j = if i ∆ j = s then drop X i j else 0 := by
  simp [drop, attach, sector, applyTwin, mulVec_diagonal, oddLabel, pairVec]

omit [Fintype J] [MeasurableSpace Ω] in
theorem moment_zero {a b : Mode k} (hab : a.1 ≠ b.1) {s : Occ k}
    (hs : s ≠ {a.1, b.1}) (X : Twin k Unit) :
    moment a (drop (applyTwin (sector Unit s) X)) b = 0 := by
  have he (x : Occ k) : (x ∆ {a.1} ∆ {b.1}) ∆ x = ({a.1, b.1} : Occ k) := by
    ext i
    by_cases ha : i = a.1
    · subst i
      by_cases h : a.1 ∈ x <;> simp [mem_symmDiff, hab, h]
    by_cases hb : i = b.1
    · subst i
      by_cases h : b.1 ∈ x <;> simp [mem_symmDiff, hab.symm, h]
    by_cases h : i ∈ x <;> simp [mem_symmDiff, ha, hb, h]
  unfold moment
  rw [Matrix.mul_assoc, Matrix.trace]
  have hz (i : Occ k) :
      (chainMajorana a * (chainMajorana b * drop (applyTwin (sector Unit s) X))) i i = 0 := by
    rw [single_row, single_row, drop_sector, he, if_neg hs.symm, mul_zero, mul_zero]
  simp only [diag_apply, hz, Finset.sum_const_zero, Complex.zero_im]

omit [Fintype J] [MeasurableSpace Ω] in
theorem moment_sum {C : Type*} (a b : Mode k) (u : Finset C)
    (F : C → Kernel k) (X : Twin k Unit) :
    moment a (drop (applyTwin (∑ c ∈ u, F c) X)) b =
      ∑ c ∈ u, moment a (drop (applyTwin (F c) X)) b := by
  have he : drop (applyTwin (∑ c ∈ u, F c) X) = ∑ c ∈ u, drop (applyTwin (F c) X) := by
    rw [applyTwin_sum]
    ext i j
    simp [drop, Matrix.sum_apply]
  rw [he]
  simp only [moment, Matrix.mul_sum, trace_sum, Complex.im_sum]

end Monitoring.Bond.Row
