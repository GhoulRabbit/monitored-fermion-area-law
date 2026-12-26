import BondMultiDetector
import RefineIntegral

/-! An edge coefficient is specified in the original Majorana basis.
Integration acts only on its scalar coefficient functions. It
preserves the distinction between the diagonal and hopping terms. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k} {B : ℝ}

structure EdgeTerms (ends : I → Occ k) (e : I) where
  n : ℕ
  ix : Fin n → Mode k
  iy : Fin n → Mode k
  c : Fin n → ℝ → ℂ
  onEdge : ∀ b, (ix b).1 ≠ (iy b).1 → ends e = {(ix b).1,(iy b).1}
  integrated : ∀ b u v, IntervalIntegrable (c b) volume u v

namespace EdgeTerms
variable {e : I} (E : EdgeTerms ends e)

def base (b : Fin E.n) := chainMajorana (E.ix b) * chainMajorana (E.iy b)

def ear (b : Fin E.n) (t : ℝ) := if (E.ix b).1 = (E.iy b).1 then E.c b t else 0

def total (t : ℝ) : Mat k := ∑ b, E.c b t • E.base b

def onsite (t : ℝ) : Mat k := ∑ b, E.ear b t • E.base b

def localMean (u v : ℝ) := Refine.mean E.onsite u v

def crossMean (u v : ℝ) := Refine.mean E.total u v - E.localMean u v

omit [DecidableEq I] in
theorem ear_int (b : Fin E.n) (u v : ℝ) : IntervalIntegrable (E.ear b) volume u v := by
  by_cases h : (E.ix b).1 = (E.iy b).1
  · rw [show E.ear b = E.c b by funext t; simp [ear,h]]
    exact E.integrated b u v
  rw [show E.ear b = fun _ => 0 by funext t; simp [ear,h]]
  exact intervalIntegrable_const

omit [DecidableEq I] in
theorem total_int : locInt E.total := locInt_linear E.base E.c E.integrated

omit [DecidableEq I] in
theorem onsite_int : locInt E.onsite := locInt_linear E.base E.ear E.ear_int

omit [DecidableEq I] in
theorem merge (u v : ℝ) : E.localMean u v + E.crossMean u v = Refine.mean E.total u v :=
  by rw [crossMean, add_comm, sub_add_cancel]

omit [DecidableEq I] in
theorem supported (u v : ℝ) : supportedPair ends e (E.localMean u v) (E.crossMean u v) := by
  refine ⟨E.n,fun b => cavg (E.c b) u v,E.ix,E.iy,E.onEdge,?_⟩
  intro y
  have hd : E.localMean u v = ∑ b, cavg (E.ear b) u v • E.base b :=
    mean_linear E.base E.ear E.ear_int u v
  have hg : Refine.mean E.total u v = ∑ b, cavg (E.c b) u v • E.base b :=
    mean_linear E.base E.c E.integrated u v
  rw [crossMean,hg,hd,← sum_sub_distrib,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : (E.ix b).1 = (E.iy b).1
  · have hc : E.ear b = E.c b := by funext t; simp [ear,he]
    simp [hc,he,base]
  have hc : cavg (E.ear b) u v = 0 := by simp [ear,he,cavg]
  simp [hc,he,smul_smul,base]

end EdgeTerms

structure Field (ends : I → Occ k) (e : I) where
  terms : EdgeTerms ends e
  b : ℝ → ℝ
  ceiling : ℝ
  measurable : Measurable b
  uniform : ∀ t, b t ≤ ceiling
  hermitian : ∀ t, (terms.total t)ᴴ = terms.total t
  bounded : ∀ t, normCap (terms.total t) (b t)

end Monitoring.Bond
