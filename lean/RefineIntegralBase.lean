import RefineAveraged
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Entrywise interval averages, including coincident endpoints -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*} [Fintype I]

def avg (f : ℝ → ℝ) (u v : ℝ) := (v-u)⁻¹ * ∫ t in u..v, f t

def cavg (f : ℝ → ℂ) (u v : ℝ) := ((v-u : ℝ) : ℂ)⁻¹ * ∫ t in u..v, f t

def mean (F : ℝ → Mat k) (u v : ℝ) : Mat k :=
  Matrix.of fun i j => cavg (fun t => F t i j) u v

def locInt (F : ℝ → Mat k) :=
  ∀ i j u v, IntervalIntegrable (fun t => F t i j) volume u v

theorem mean_entry (F : ℝ → Mat k) (i j : Occ k) (u v : ℝ) :
    mean F u v i j = cavg (fun t => F t i j) u v := rfl

theorem cavg_ofReal (f : ℝ → ℝ) (u v : ℝ) :
    cavg (fun t => (f t : ℂ)) u v = (avg f u v : ℂ) := by
  rw [cavg,avg,intervalIntegral.integral_ofReal,Complex.ofReal_mul,Complex.ofReal_inv]

theorem cavg_conj (f : ℝ → ℂ) (u v : ℝ) :
    cavg (fun t => star (f t)) u v = star (cavg f u v) := by
  simp only [cavg,Complex.star_def,intervalIntegral,integral_conj,
    map_mul,map_inv₀,Complex.conj_ofReal,map_sub]

theorem mean_hermitian (hh : ∀ t, (F t)ᴴ = F t) (u v : ℝ) :
    (mean F u v)ᴴ = mean F u v := by
  ext i j
  rw [conjTranspose_apply,mean_entry,← cavg_conj,mean_entry]
  simp only [← Matrix.conjTranspose_apply,hh]

theorem cavg_total (f : ℝ → ℂ) (u v : ℝ) :
    (v-u) • cavg f u v = ∫ t in u..v, f t := by
  by_cases huv : v=u
  · subst v; simp
  rw [Complex.real_smul,cavg,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv)),one_mul]

theorem mean_additive (hi : locInt F) (u v w : ℝ) :
    (w-u) • mean F u w = (v-u) • mean F u v + (w-v) • mean F v w := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,mean_entry,cavg_total]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi i j u v) (hi i j v w)).symm

theorem mean_add (hi : locInt F) (hg : locInt G) (u v : ℝ) :
    mean (fun t => F t + G t) u v = mean F u v + mean G u v := by
  ext i j
  simp only [mean_entry,Matrix.add_apply,cavg]
  rw [intervalIntegral.integral_add (hi i j u v) (hg i j u v),mul_add]

theorem cavg_sum {u v : ℝ} (z : I → ℝ → ℂ) (hz : ∀ i, IntervalIntegrable (z i) volume u v) :
    cavg (fun t => ∑ i, z i t) u v = ∑ i, cavg (z i) u v := by
  simp only [cavg]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hz i),Finset.mul_sum]

theorem cavg_mul_const (f : ℝ → ℂ) (u v : ℝ) (a : ℂ) :
    cavg (fun t => f t * a) u v = cavg f u v * a := by
  rw [cavg,cavg,intervalIntegral.integral_mul_const,mul_assoc]

theorem cavg_const_mul (f : ℝ → ℂ) (u v : ℝ) (a : ℂ) :
    cavg (fun t => a * f t) u v = a * cavg f u v := by
  rw [cavg,cavg,intervalIntegral.integral_const_mul,mul_left_comm]

theorem mean_linear (A : I → Mat k) (z : I → ℝ → ℂ)
    (hz : ∀ i u v, IntervalIntegrable (z i) volume u v) (u v : ℝ) :
    mean (fun t => ∑ i, z i t • A i) u v = ∑ i, cavg (z i) u v • A i := by
  ext i j
  simp only [mean_entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [cavg_sum (fun q t => z q t * A q i j) (fun q => (hz q u v).mul_const _)]
  exact sum_congr rfl fun q _ => cavg_mul_const _ _ _ _

theorem locInt_linear (A : I → Mat k) (z : I → ℝ → ℂ)
    (hz : ∀ i u v, IntervalIntegrable (z i) volume u v) :
    locInt (fun t => ∑ i, z i t • A i) := by
  intro i j u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  convert IntervalIntegrable.sum univ
    (f:=fun q t => z q t * A q i j) (fun q _ => (hz q u v).mul_const _) using 1
  funext t
  rw [Finset.sum_apply]

end Monitoring.Refine
