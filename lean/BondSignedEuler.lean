import BondTernary
import BondSlabSign

/-! Euler words with sitewise symmetries give an actual family of
limiting switches with pointwise selection at every nonzero face. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Approximation Frontier
variable {k : ℕ} {I : Type*} [DecidableEq I] {Ω : Type} [MeasurableSpace Ω]
  {ξ : Measure Ω} {l : List I} {R h ν τ : ℝ} {ends : I → Finset (Fin k)}
  {W : ℕ → (I → ℂ) → Ω → Mat k}

theorem signed_euler (hr : 1 ≤ R)
    (hw : ∀ n, ∃ a b, EulerWord l R ξ (W n) a b ∧
       a ≤ l.length * τ * h ∧ b ≤ l.length * τ * ν)
    (hg : ∀ y ∈ switches l, Refinement ξ (fun n => W n y))
    (hf : ∀ j n, Flip (atSite j) (fun e => decide (j ∈ ends e)) (W n)) :
    ∃ U : (I → ℂ) → Ω → Mat k,
      UniformApprox ξ l U R (fullRate l R h ν τ) ∧ (∀ y, entrywise (U y)) ∧
      (∀ y ∈ switches l, strong ξ (fun n => W n y) (U y)) ∧
      ∀ j, Flip (atSite j) (fun e => decide (j ∈ ends e)) U := by
  obtain ⟨U,_,hu,hc⟩ := euler_limit hr hw hg
  have hentry (n : ℕ) (y : I → ℂ) : entrywise (W n y) := by
    obtain ⟨_,_,he,ha,hb⟩ := hw n
    exact (he.total hr ha hb).entries y
  obtain ⟨V,hf',hv,ht⟩ := restore_flip (p:=atSite) (v:=fun j e => decide (j ∈ ends e))
    hf hentry hu hc
  exact ⟨V,uniform_of_euler hr hw (fun y hy => (ht y hy).in_measure
    (fun n => hentry n y) (hv y)),hv,ht,hf'⟩

end Monitoring.Bond