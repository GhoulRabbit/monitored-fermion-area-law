import BondFactors

/-! Exact matrix exponentials in the original basis. Real and imaginary
rotations use the same spectral decomposition, also on a zero step. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Function
variable {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
    {l : List I} {R dt h : ℝ} {A : Matrix D D ℂ}

def driven (A : Matrix D D ℂ) (dt : ℝ) (e : I) (y : I → ℂ) (_ : ℝ) :=
    NormedSpace.exp ℂ ((-Complex.I * y e * dt) • A)

def shaken (A : Matrix D D ℂ) (dt : ℝ) (e : I) (y : I → ℂ) (x : ℝ) :=
    NormedSpace.exp ℂ ((-Complex.I * y e * whiteStep dt x) • A)

theorem driven_block (ha : A.IsHermitian) (hc : normCap A h)
    (ht : 0 ≤ dt) {e : I} (he : e ∈ l) :
    AnalyticBlock white l R (driven A dt e) (dt * (2*R*h)) := by
  let U : Matrix D D ℂ := ha.eigenvectorUnitary
  let b := ha.eigenvalues
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have hv : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have hs : A = rotate U (fun i => (b i:ℂ)) := ha.spectral_theorem
  have heq : driven A dt e = drive U b dt e := by
    funext y x
    rw [driven,hs,rotate_exp hu hv]
    unfold drive gate
    apply congrArg (rotate U)
    funext i
    simp only [sample,Pi.zero_apply,zero_mul,zero_add]
    apply congrArg Complex.exp
    ring
  rw [heq]
  exact drive_block hu hv ht (normCap.spectrum hu (hs ▸ hc)) he

theorem shaken_block (ha : A.IsHermitian) (hc : normCap A h)
    (ht : 0 ≤ dt) {e : I} (he : e ∈ l) :
    AnalyticBlock white l R (shaken A dt e) (dt * (2*R^2*h^2)) := by
  let U : Matrix D D ℂ := ha.eigenvectorUnitary
  let b := ha.eigenvalues
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have hv : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have hs : A = rotate U (fun i => (b i:ℂ)) := ha.spectral_theorem
  have heq : shaken A dt e = kick U b dt e := by
    funext y x
    rw [shaken,hs,rotate_exp hu hv]
    unfold kick gate
    apply congrArg (rotate U)
    funext i
    simp only [sample,Pi.zero_apply,add_zero]
    apply congrArg Complex.exp
    ring
  rw [heq]
  exact kick_block hu hv ht (normCap.spectrum hu (hs ▸ hc)) he

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {K : (I → ℂ) → Ω → Operator D}

omit [DecidableEq D] in
theorem AnalyticBlock.pull {f : Λ → Ω} (hk : AnalyticBlock ξ l R K h)
    (hf : MeasurePreserving f η ξ) :
    AnalyticBlock η l R (fun y x => K y (f x)) h := by
  refine ⟨fun y => (hk.entries y).precompose hf.measurable,
    fun i hi y => (hk.sections i hi y).precompose
      (measurable_fst.prodMk (hf.measurable.comp measurable_snd)),
    fun i hi y x => hk.entire i hi y (f x),?_⟩
  intro y hy
  have hb := hk.cost y hy
  refine ⟨hb.1.precompose hf.measurable,?_⟩
  intro x
  obtain ⟨hi,hb'⟩ := hb.2 x
  refine ⟨(hf.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← hf.map_eq] at hi hb'
  rw [integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable] at hb'
  exact hb'

end Monitoring.Bond