import Monitoring.ClipNorm

/-! Occupation weights of a physical output. The left and right frames
may depend on the record. No ratio is inverted. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
variable {k m n : ℕ} {E : Type*} [Fintype E] {b s : ℝ}

abbrev Data (k : ℕ) := Parameters (chainMajorana (k := k))

def singularProduct (r : Box k) (I : Occ k) := ∏ i ∈ I, (r i).val

def unweighted (Q : Oriented k) (X : Matrix (Occ k) E ℂ) (s p : ℝ) (I : Occ k) :=
  s^2 * probabilities Q X I / p

theorem weight_factor (c : ℝ) (f : E → ℂ) :
    weight (fun j => (c:ℂ) * f j) = c^2 * weight f := by
  simp only [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

theorem row_factor (P : Oriented k) (X : Matrix (Occ k) E ℂ) (c : ℝ) (I : Occ k) :
    probabilities P ((c:ℂ) • X) I = c^2 * probabilities P X I := by
  have e : auxRows P ((c:ℂ) • X) I = fun j => (c:ℂ) * auxRows P X I j := by
    funext j
    rw [auxRows,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,auxRows]
  rw [probabilities,e,weight_factor,probabilities]

omit [Fintype E] in
theorem rows_normal {K : Mat k} {t : Data k}
    (eq : K = (s : ℂ) • normal chainMajorana t) (X : Matrix (Occ k) E ℂ)
    (I : Occ k) :
    auxRows t.1 (K * X) I = fun j =>
      ((s * singularProduct t.2.2 I : ℝ) : ℂ) * auxRows t.2.1 X I j := by
  have e : (matrixOf t.1)ᴴ * (K * X) =
      (s:ℂ) • (occDiag t.2.2 * ((matrixOf t.2.1)ᴴ * X)) := by
    change K = (s:ℂ) • (matrixOf t.1 * occDiag t.2.2 * (matrixOf t.2.1)ᴴ) at eq
    rw [eq,Matrix.smul_mul,Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixOf t.1)ᴴ (matrixOf t.1),
        Matrix.mul_eq_one_comm.mp (unitOf t.1),Matrix.one_mul]
  funext j
  rw [auxRows,e,Matrix.smul_apply,smul_eq_mul,occDiag,diagonal_mul,singularProduct,
    Complex.ofReal_mul,Complex.ofReal_prod,mul_assoc]
  rfl

theorem occupation_rule {K : Mat k} {t : Data k}
    (eq : K = (s : ℂ) • normal chainMajorana t) (X : Matrix (Occ k) E ℂ)
    (I : Occ k) :
    probabilities t.1 (normalize (K * X)) I =
      unweighted t.2.1 X s (probabilityWeight (K * X)) I * ∏ i ∈ I, (t.2.2 i).val^2 := by
  rw [normalize,row_factor,scale_sq,probabilities,rows_normal eq,weight_factor,
    mul_pow,singularProduct,← Finset.prod_pow,unweighted,probabilities]
  ring

theorem physical_cost (hb : 0 < b) (hu : b ≤ 1/2) (P : Oriented (m+n))
    {Y : Matrix (Occ (m+n)) E ℂ} (hp : 0 < probabilityWeight Y) :
    0 < loss b (probabilities P (normalize Y)) ∧
      trajectoryEntropy b (block m n Y) ≤
        spectralRenyi b (values (slab m n (matrixOf P) ∅)) +
        Real.log (loss b (probabilities P (normalize Y))) / (1-b) := by
  have hn : ∑ i, values (block m n (normalize Y)) i = 1 :=
    (weight_sum _).symm.trans ((block_weight _).trans (normalize_one hp))
  have h := output_cost hb hu P (normalize Y) hn
  rwa [block_normalize,normalized_renyi hu] at h

end Monitoring.Clip
