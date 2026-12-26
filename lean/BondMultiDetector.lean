import BondMultiSpectral

/-! A readout at arbitrary phase and a diagonal one-site potential.
The two deterministic eigenvalues need not be opposites. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k} {B : ℝ}

def readCoefficient (γ φ : ℝ) := (Real.sqrt γ : ℂ) * Complex.exp ((φ:ℂ)*Complex.I)

theorem coefficient_square {γ : ℝ} (hg : 0 ≤ γ) (φ : ℝ) :
    readCoefficient γ φ ^ 2 = (γ:ℂ) * Complex.exp (((2*φ:ℝ):ℂ)*Complex.I) := by
  rw [readCoefficient,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt hg,pow_two,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem coefficient_norm {γ : ℝ} (hg : 0 ≤ γ) (φ : ℝ) :
    Complex.normSq (readCoefficient γ φ) = γ := by
  rw [Complex.normSq_eq_norm_sq,readCoefficient,norm_mul,Complex.norm_exp_ofReal_mul_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hg]

theorem scalar_read {γ s : ℝ} (hg : 0 ≤ γ) (hs : s^2 = 1) (φ t z : ℝ) :
    localAmplitude γ t φ z 0 s =
      Complex.exp (readCoefficient γ φ * ((s/2:ℝ):ℂ) * (z:ℂ) +
        offset (readCoefficient γ φ) 0 (s/2) t) := by
  unfold localAmplitude offset phase reading
  rw [coefficient_square hg,coefficient_norm hg,← Complex.ofReal_pow,div_pow,hs]
  apply congrArg Complex.exp
  unfold readCoefficient
  push_cast
  ring

def numberSpectrum (i : Fin k) : Refine.Spectrum k (1/2) :=
  ⟨1,by simp,by simp,fun s => if i ∈ s then 1/2 else (-1)/2,
    fun s => by dsimp only; split <;> norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]⟩

def detection (i : Fin k) (γ φ : ℝ) : Channel k :=
  ⟨1/2,readCoefficient γ φ,0,fun _ _ => numberSpectrum i⟩

theorem detection_action (i : Fin k) {γ : ℝ} (hg : 0 ≤ γ) (φ u v z : ℝ) :
    (detection i γ φ).pulse u v z =
      twoValues i (localAmplitude γ (v-u) φ z 0 (-1)) (localAmplitude γ (v-u) φ z 0 1) := by
  simp only [Channel.pulse,detection,numberSpectrum,rawPulse,Bond.rotate,
    Matrix.one_mul,conjTranspose_one,Matrix.mul_one,twoValues]
  apply congrArg Matrix.diagonal
  funext s
  by_cases hs : i ∈ s
  · simp only [if_pos hs]
    exact (scalar_read (s:=1) hg (by norm_num) _ _ _).symm
  simp only [if_neg hs]
  exact (scalar_read (s:=-1) hg (by norm_num) _ _ _).symm

def siteEnergy (i : Fin k) (a b : ℝ) : Mat k :=
  twoValues i (a:ℂ) (b:ℂ)

def siteSpectrum (i : Fin k) (a b : ℝ) (ha : |a| ≤ B) (hb : |b| ≤ B) : Refine.Spectrum k B :=
  ⟨1,by simp,by simp,fun s => if i ∈ s then b else a,fun s => by dsimp only; split <;> assumption⟩

def potential (i : Fin k) (a b : ℝ → ℝ → ℝ)
    (ha : ∀ u v, |a u v| ≤ B) (hb : ∀ u v, |b u v| ≤ B) : Channel k :=
  ⟨B,0,1,fun u v => siteSpectrum i _ _ (ha u v) (hb u v)⟩

theorem potential_matrix (i : Fin k) (a b : ℝ → ℝ → ℝ)
    (ha : ∀ u v, |a u v| ≤ B) (hb : ∀ u v, |b u v| ≤ B) (u v : ℝ) :
    (potential i a b ha hb).matrix u v = siteEnergy i (a u v) (b u v) := by
  simp only [Channel.matrix,potential,siteSpectrum,generator,Bond.rotate,
    Matrix.one_mul,conjTranspose_one,Matrix.mul_one,siteEnergy,twoValues]
  apply congrArg Matrix.diagonal
  funext s
  split <;> rfl

theorem potential_action (i : Fin k) (a b : ℝ → ℝ → ℝ)
    (ha : ∀ u v, |a u v| ≤ B) (hb : ∀ u v, |b u v| ≤ B) (u v z : ℝ) :
    (potential i a b ha hb).pulse u v z =
      twoValues i (localAmplitude 0 (v-u) 0 z (-a u v*(v-u)) (-1))
        (localAmplitude 0 (v-u) 0 z (-b u v*(v-u)) 1) := by
  simp only [Channel.pulse,potential,siteSpectrum,rawPulse,Bond.rotate,Matrix.one_mul,
    conjTranspose_one,Matrix.mul_one,twoValues]
  apply congrArg Matrix.diagonal
  funext s
  by_cases hs : i ∈ s <;> simp [hs,localAmplitude,offset,reading,phase] <;>
    apply congrArg Complex.exp <;> ring

end Monitoring.Bond
