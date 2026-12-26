import BondSingleLayer
import SearchRowsData

/-! The ordinary density matrix is a vector on a doubled occupation space.
Its second factor is the reflected complex conjugate. The two masks are
the same ones used for the symmetric two-copy action. -/
noncomputable section
namespace Monitoring.Bond.Row
open Matrix Finset Twist Frame Clip Sector Frontier
open scoped Kronecker
variable {k : ℕ} {I Ω : Type*} [DecidableEq I]
    {K : (I → ℂ) → Ω → Mat k} {j : Fin k} {v : I → Bool}

abbrev Kernel (k : ℕ) := DoubleOp (Occ k × Unit)

def pair (A B : Mat k) : Kernel k :=
  onFirst Unit A ⊗ₖ ((onFirst Unit B)ᴴ)ᵀ

def rowPair (K : (I → ℂ) → Ω → Mat k) (y : I → ℂ) (ω : Ω) : Kernel k :=
  pair (K y ω) (K (mirror y) ω)

theorem pair_product (A B : Mat k) :
    pair (A * B) (A * B) = pair A A * pair B B := by
  have he : onFirst Unit (A * B) = onFirst Unit A * onFirst Unit B := by
    simp only [onFirst, ← mul_kronecker_mul, Matrix.mul_one]
  rw [pair, he, conjTranspose_mul, transpose_mul, pair, pair, ← mul_kronecker_mul]

theorem apply_pair (A B : Mat k) (X : Twin k Unit) :
    applyTwin (pair A B) X = onFirst Unit A * X * (onFirst Unit B)ᴴ := by
  rw [pair, applyTwin_kron, transpose_transpose]

theorem mirror_exterior (s : Finset I) (y : I → ℂ) :
    mirror (exterior s y) = exterior s (mirror y) := by
  funext i
  by_cases hi : i ∈ s <;> simp [mirror, exterior, hi]

theorem apply_parity (s : Finset I) (l : List I) (t : Finset I) (X : Twin k Unit) :
    (fun ω => applyTwin (byParity s l (fun x => rowPair K (exterior t x)) 0 ω) X) =
      byParity s l (extension (fun y => K (exterior t y)) X) 0 := by
  rw [parity_twin]
  simp only [rowPair, apply_pair, mirror_exterior, extension, amp, onFirst]
  rfl

omit [DecidableEq I] in
theorem mirror_toggle (v : I → Bool) (y : I → ℂ) :
    mirror (toggled v y) = toggled v (mirror y) := by
  funext i
  cases he : v i <;> simp [mirror, toggled, character, he]

omit [DecidableEq I] in
theorem row_flip (h : Flip (atSite j) v K) :
    Covariant (characterMap Unit j) v (rowPair K) 1 := by
  intro y ω
  rw [one_smul]
  ext a b
  simp only [characterMap, LinearMap.coe_mk, AddHom.coe_mk, of_apply, oddLabel, bit_xor,
    rowPair, pair, onFirst, kroneckerMap_apply, transpose_apply, conjTranspose_apply,
    mirror_toggle, h y ω, h (mirror y) ω, grade_entries, StarMul.star_mul,
    apply_ite star, star_one, star_neg]
  ring

theorem selection (h : Flip (atSite j) v K)
    (s t : Occ k) (a : Finset I) {l : List I} (hl : l.Nodup) {ω : Ω}
    (hn : sector Unit s * byParity a l (rowPair K) 0 ω * sector Unit t ≠ 0) :
    Frontier.bit j s = Frontier.bit j t * signOf v a l := by
  have he := (row_flip h).selection a hl ω (both Unit s t) (both_character j s t) hn
  rw [one_mul] at he
  rw [← he, ← mul_assoc, mul_comm (Frontier.bit j t) (Frontier.bit j s), mul_assoc]
  have hs : Frontier.bit j t * Frontier.bit j t = 1 := by
    by_cases ht : j ∈ t <;> simp [Frontier.bit, character, ht]
  rw [hs, mul_one]

end Monitoring.Bond.Row
