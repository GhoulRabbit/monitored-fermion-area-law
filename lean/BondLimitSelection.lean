import BondMixedGate
import BondUniform

/-! The sign selection rule survives the same finite collection of
real-switch limits as the prices. It need not be imposed separately
on the continuum matrix family. The full-measure event is uniform
over the input operator, profile and both face bits. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Approximation Frame Clip Sector Twist
open scoped Kronecker ComplexConjugate

variable {Ω : Type} {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
    {l : List I} {p : D → Bool} {v : I → Bool}
    {K L : (I → ℂ) → Ω → Operator D}
    {B A : ℕ → (I → ℂ) → Ω → Operator D}

theorem pass_selection (hl : l.Nodup)
    (hb : ∀ n, Flip p v (B n)) (ha : ∀ n, Flip p v (A n)) {ω : Ω}
    (hk : ∀ y ∈ switches l, ∀ i j, Tendsto (fun n => B n y ω i j) atTop (𝓝 (K y ω i j)))
    (hq : ∀ y ∈ switches l, ∀ i j, Tendsto (fun n => A n y ω i j) atTop (𝓝 (L y ω i j)))
    (s : Finset I) (b c : Bool) (X : Operator D)
    (hne : project p c (byParity s l
      (fun y ω => K y ω * project p b X * L y ω) 0 ω) ≠ 0) :
    character c = character b * signOf v s l := by
  by_contra h
  let F := fun n y ω => B n y ω * project p b X * A n y ω
  let G := fun y ω => K y ω * project p b X * L y ω
  have h0 : ∀ n, project p c (byParity s l (F n) 0 ω) = 0 := by
    intro n
    by_contra hne'
    exact h ((hb n).selection (ha n) b c X hl s hne')
  have he : ∀ i j, Tendsto (fun n => byParity s l (F n) 0 ω i j)
      atTop (𝓝 (byParity s l G 0 ω i j)) := by
    apply parity_limit s
    intro y hy i j
    simp only [F,G,Matrix.mul_apply]
    apply tendsto_finset_sum
    intro a _
    exact (tendsto_finset_sum _ fun d _ => (hk y hy i d).mul_const _).mul (hq y hy a j)
  apply hne
  ext i j
  change parityBlock p c (byParity s l G 0 ω) i j = 0
  have he' : ∀ n, parityBlock p c (byParity s l (F n) 0 ω) i j = 0 :=
    fun n => congrArg (fun Z : Operator D => Z i j) (h0 n)
  simp only [parityBlock,of_apply] at he' ⊢
  split
  · rename_i h1
    simp only [if_pos h1] at he'
    exact tendsto_nhds_unique (he i j) (by simp only [he']; exact tendsto_const_nhds)
  · rfl

variable [MeasurableSpace Ω] {ξ : Measure Ω} {k : ℕ}
    {J : Type*} [DecidableEq J] [Fintype J] {q : Occ k → Bool}
    {U : (I → ℂ) → Ω → Mat k} {W : ℕ → (I → ℂ) → Ω → Mat k}

theorem limit_selection (hl : l.Nodup)
    (hf : ∀ n, Flip q v (W n))
    (hc : ∀ y ∈ switches l, converges ξ (fun n => W n y) (U y)) :
    ∀ᵐ ω ∂ξ, ∀ (s : Finset I) (b c : Bool) (X : Operator (Occ k × J)),
      let p := fun i : Occ k × J => q i.1
      (project p c (byParity s l (extension U (project p b X)) 0 ω) ≠ 0 ∨
       project p c (byParity s l (fun y ω =>
         amp J (U y ω) * project p b X * (amp J (U y ω))ᵀ) 0 ω) ≠ 0) →
      character c = character b * signOf v s l := by
  obtain ⟨r,_,ht⟩ := switch_seq hc
  filter_upwards [ht] with ω hω
  intro s b c X p hX
  have hW := fun n => (hf (r n)).spectator J
  have ha : ∀ y ∈ switches l, ∀ i j,
      Tendsto (fun n => amp J (W (r n) y ω) i j) atTop (𝓝 (amp J (U y ω) i j)) := by
    intro y hy i j
    simp only [amp,kronecker_apply]
    exact (hω y hy _ _).mul_const _
  rcases hX with hs|hs
  · refine pass_selection (K:=fun y ω => amp J (U y ω)) (L:=fun y ω => (amp J (U (mirror y) ω))ᴴ) (ω:=ω) hl hW
      (fun n => (hW n).reflected) ha ?_ s b c X hs
    intro y hy i j
    simp only [mirror_switches hy,conjTranspose_apply,Complex.star_def]
    exact (Complex.continuous_conj.tendsto _).comp (ha y hy j i)
  · exact pass_selection (K:=fun y ω => amp J (U y ω)) (L:=fun y ω => (amp J (U y ω))ᵀ) (ω:=ω) hl hW
      (fun n => (hW n).transpose) ha (fun y hy i j => ha y hy j i) s b c X hs

end Monitoring.Bond