import BondTravel
import BondBundleRun

/-! Apply the initial partial parity projection before pricing the
first marks. It is idempotent, so no physical operator is changed. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {D : Occ k} {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}

theorem mask_square (D s : Occ k) : mask J D s * mask J D s = mask J D s := by
  rw [mask,diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq]
    split <;> simp
  simp [diagonal_apply_ne _ he]

def initial (t : Finset (Key n k I)) (g : Tape k I n) (X : Twin k J) :=
  applyTwin (mask J (sites (footprint t) 0) (read n g 0).2.2) X

def faceAt (m : ℕ) (c : Key n k I) : Occ k :=
  if hm : m < n+1+1 then cutOf c ⟨m,hm⟩ else ∅

omit [Fintype I] [DecidableEq I] in
theorem face_eq (j : Fin (n+1+1)) (c : Key n k I) : faceAt j.val c = cutOf c j := by
  simp [faceAt,j.isLt]

omit [Fintype I] [DecidableEq I] in
theorem face_last : (faceAt (n+1) : Key n k I → Occ k) = finalSites univ := by
  funext c
  change faceAt (Fin.last (n+1)).val c = _
  rw [face_eq,cut_final,finalSites,univ_inter]

theorem run_eq (ends : I → Occ k) (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (t : Finset (Key n k I)) (g : Tape k I n) (X : Twin k J) (m : ℕ) (ω : Ω) :
    runLayers (restricted J ends A U t g) (initial t g X) (m+1) ω =
    applyTwin (series (restricted J ends A U t g) m ω) X := by
  induction m with
  | zero =>
    simp only [runLayers,series,initial,← applyTwin_mul]
    unfold restricted slice through
    rw [Matrix.mul_assoc _ (mask _ _ _),mask_square]
  | succ m ih => simp only [runLayers,series,applyTwin_mul] at ih ⊢; exact congrArg _ ih

theorem run_odd (ends : I → Occ k) (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (hj : joined g) (ht : t ⊆ marks ends D g) (X : Twin k J) (m : ℕ)
    (hm : m ≤ n+1) (ω : Ω) (hc : c ∈ t) :
    oddOn (faceAt m c) (runLayers (restricted J ends A U t g) (initial t g X) m ω) := by
  cases m with
  | zero =>
    let j : Fin (n+1) := 0
    change oddOn (faceAt j.castSucc.val c) (initial t g X)
    rw [face_eq,cut_lower,(layer_masks (ht hc) j).2]
    intro x hx
    exact mask_odd _ _ _ x (mem_inter.mpr ⟨layer_in hc j (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
  | succ m =>
    let j : Fin (n+1) := ⟨m,by omega⟩
    change oddOn (faceAt j.succ.val c) _
    rw [face_eq,runLayers]
    exact odd_slice hj ht hc j ω _

end Monitoring.Bond
