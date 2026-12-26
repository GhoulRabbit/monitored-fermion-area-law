import BondMultiVary

/-! The spectral form used for comparing resolutions is obtained
from the same Hermitian matrix as the original dynamics. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k} {B : ℝ}

def toSpectrum (M : Mat k) (hh : Mᴴ = M) (hc : normCap M B) : Refine.Spectrum k B := by
  let h : M.IsHermitian := hh
  let U : Mat k := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have hv : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have hs : M = Bond.rotate U (fun i => (h.eigenvalues i:ℂ)) := h.spectral_theorem
  exact ⟨U,hu,hv,h.eigenvalues,normCap.spectrum hu (hs ▸ hc)⟩

theorem spectrum_same (M : Mat k) (hh : Mᴴ = M) (hc : normCap M B) :
    generator (toSpectrum M hh hc).U (toSpectrum M hh hc).value = M := by
  let h : M.IsHermitian := hh
  exact h.spectral_theorem.symm

theorem spectral_drift (S : Refine.Spectrum k B) (t z : ℝ) :
    rawPulse S.U S.value 0 1 t z =
      NormedSpace.exp ℂ ((-Complex.I * (t:ℂ)) • generator S.U S.value) := by
  rw [generator,rotate_exp S.left S.right,rawPulse]
  apply congrArg (Bond.rotate S.U)
  funext i
  apply congrArg Complex.exp
  simp [offset,reading,phase]
  ring

theorem spectral_noise (S : Refine.Spectrum k B) (t z : ℝ) :
    rawPulse S.U S.value (-Complex.I) 0 t z =
      NormedSpace.exp ℂ ((-Complex.I * (z:ℂ)) • generator S.U S.value) := by
  rw [generator,rotate_exp S.left S.right,rawPulse]
  apply congrArg (Bond.rotate S.U)
  funext i
  apply congrArg Complex.exp
  simp [offset,reading,phase,Complex.I_sq]
  ring

def spectralPath (M : ℝ → ℝ → Mat k) (hh : ∀ u v, (M u v)ᴴ = M u v)
    (hc : ∀ u v, normCap (M u v) B) (w : ℂ) (a : ℝ) : Refine.Channel k :=
  ⟨B,w,a,fun u v => toSpectrum (M u v) (hh u v) (hc u v)⟩

theorem spectralPath_matrix (M : ℝ → ℝ → Mat k) (hh : ∀ u v, (M u v)ᴴ = M u v)
    (hc : ∀ u v, normCap (M u v) B) (w : ℂ) (a u v : ℝ) :
    (spectralPath M hh hc w a).matrix u v = M u v :=
  spectrum_same (M u v) (hh u v) (hc u v)

theorem spectralPath_drift (M : ℝ → ℝ → Mat k) (hh : ∀ u v, (M u v)ᴴ = M u v)
    (hc : ∀ u v, normCap (M u v) B) (u v z : ℝ) :
    (spectralPath M hh hc 0 1).pulse u v z =
      NormedSpace.exp ℂ ((-Complex.I * ((v-u:ℝ):ℂ)) • M u v) := by
  rw [Channel.pulse]
  exact (spectral_drift (toSpectrum _ (hh u v) (hc u v)) (v-u) z).trans
    (by rw [spectrum_same])

theorem spectralPath_noise (M : ℝ → ℝ → Mat k) (hh : ∀ u v, (M u v)ᴴ = M u v)
    (hc : ∀ u v, normCap (M u v) B) (u v z : ℝ) :
    (spectralPath M hh hc (-Complex.I) 0).pulse u v z =
      NormedSpace.exp ℂ ((-Complex.I * (z:ℂ)) • M u v) := by
  exact (spectral_noise (toSpectrum _ (hh u v) (hc u v)) (v-u) z).trans
    (by rw [spectrum_same])

end Monitoring.Bond
