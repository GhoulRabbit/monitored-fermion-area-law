import Monitoring.SectorPair
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The word basis fills the entire operator space. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Module
variable {k : ℕ}

def synthesis (k : ℕ) : (Index k → ℂ) →ₗ[ℂ] Mat k where
  toFun x := ∑ I, x I • word I
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

def coeff (X : Mat k) (I : Index k) := pair X (word I)

theorem analysis_synthesis (x : Index k → ℂ) : coeff (synthesis k x) = x := by
  funext I
  change pair (∑ J, x J • word J) (word I) = x I
  simp [pair_sum_left,pair_left,orthogonal]

theorem dim_match (k : ℕ) : finrank ℂ (Index k → ℂ) = finrank ℂ (Mat k) := by
  change finrank ℂ (Index k → ℂ) = finrank ℂ (Matrix (Occ k) (Occ k) ℂ)
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_fintype_fun_eq_card]
  simp only [Index,Occ,Fintype.card_finset,mode_card,Fintype.card_fin,two_mul,pow_add]

theorem word_expansion (X : Mat k) : ∑ I, coeff X I • word I = X := by
  have inj : Function.Injective (synthesis k) :=
    Function.LeftInverse.injective (g := coeff) analysis_synthesis
  have surj : Function.Surjective (synthesis k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_match k)).mp inj
  obtain ⟨x,rfl⟩ := surj X
  rw [analysis_synthesis]
  rfl

theorem parseval (A B : Mat k) :
    ∑ J, coeff A J * star (coeff B J) = pair A B := by
  conv_rhs => rhs; rw [← word_expansion B]
  rw [pair_sum_right]
  exact sum_congr rfl fun J _ => by rw [pair_right,mul_comm]; rfl

end Monitoring.Sector
