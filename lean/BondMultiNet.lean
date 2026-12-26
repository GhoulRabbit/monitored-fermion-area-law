import BondMultiTorus
import BondGram

/-! A joint invariant for the construction of physical circuits. The
edge account contains logarithmic moment bounds. The separate site
account is used only for isolated odd sites. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open Approximation
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}
variable [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}
    {d₁ d₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ}

theorem complete_independent [SFinite ξ] [SFinite η] {K : Ω → Mat k} {L : Λ → Mat k} (hk : Sector.complete ξ K) (hl : Sector.complete η L) :
    Sector.complete (ξ.prod η) (fun p => L p.2 * K p.1) := by
  refine ⟨(hl.1.precompose measurable_snd).product (hk.1.precompose measurable_fst),?_⟩
  intro i j
  let f := fun (r s : Occ k) ω => star (K ω r i) * K ω s j
  let g := fun (r s : Occ k) ω => ((L ω)ᴴ * L ω) r s
  have h1 (r s : Occ k) : Integrable (f r s) ξ :=
    (toL2_inner (entries_L2 hk r i) (entries_L2 hk s j)).1
  have h2 (r s : Occ k) := (hl.2 r s).1
  have h3 (r s : Occ k) : Integrable (fun p => f r s p.1 * g r s p.2) (ξ.prod η) :=
    (h1 r s).mul_prod (h2 r s)
  have h4 (r : Occ k) : Integrable (fun p => ∑ s, f r s p.1 * g r s p.2) (ξ.prod η) :=
    integrable_finset_sum _ fun s _ => h3 r s
  have he (p : Ω × Λ) : ((L p.2 * K p.1)ᴴ * (L p.2 * K p.1)) i j =
      ∑ r, ∑ s, f r s p.1 * g r s p.2 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (L p.2)ᴴ,Matrix.mul_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [conjTranspose_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold f g
    ring
  simp_rw [he]
  refine ⟨integrable_finset_sum _ fun r _ => h4 r,?_⟩
  rw [integral_finset_sum _ (fun r _ => h4 r),← (hk.2 i j).2]
  simp only [Matrix.mul_apply,conjTranspose_apply]
  rw [integral_finset_sum _ (fun r _ => h1 r r)]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ (fun s _ => h3 r s)]
  have hi (s : Occ k) : (∫ p, f r s p.1 * g r s p.2 ∂ξ.prod η) =
      (∫ ω, f r s ω ∂ξ) * (1 : Mat k) r s := by
    rw [integral_prod_mul (f r s) (g r s)]
    exact congrArg ((∫ ω, f r s ω ∂ξ) * ·) (hl.2 r s).2
  simp_rw [hi]
  simp [one_apply,f]


theorem preserve_complete {A : Ω → Mat k} {f : Λ → Ω} (hf : MeasurePreserving f η ξ)
    (ha : Sector.complete ξ A) : Sector.complete η (fun w => A (f w)) := by
  refine ⟨ha.1.precompose hf.measurable,?_⟩
  intro i j
  obtain ⟨hi,he⟩ := ha.2 i j
  refine ⟨(hf.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← hf.map_eq] at hi he
  rw [integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable] at he
  exact he

omit [DecidableEq I] [MeasurableSpace Ω] [MeasurableSpace Λ] in
theorem gates.product (hK : gates ends K) (hL : gates ends L) :
    gates ends (fun y (v : Ω × Λ) => L y v.2 * K y v.1) := by
  intro v
  obtain ⟨w,hw,ew⟩ := hK v.1
  obtain ⟨u,hu,eu⟩ := hL v.2
  refine ⟨u ++ w,?_,?_⟩
  · intro s hs
    exact (List.mem_append.mp hs).elim (hu _) (hw _)
  intro y
  simp only [ew,eu,runWord,List.map_append,List.prod_append]

structure Net (J : Type*) [Fintype J] [DecidableEq J] (ends : I → Occ k) (R : ℝ)
    (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k) (d : I → ℝ) (p : Fin k → ℝ) : Prop where
  word : gates ends K
  entries : ∀ y, entrywise (K y)
  complete : ∀ A, Sector.complete ξ (K (activate A))
  bill : ∀ F T S, shield ends F T S →
    Flow J ξ F R S (fun y => K (clamp F T y)) (∑ e ∈ F, d e) (∑ i ∈ S, p i)

theorem Net.fresh [SFinite ξ] [SFinite η] (hK : Net J ends R ξ K d₁ p₁)
    (hL : Net J ends R η L d₂ p₂) :
    Net J ends R (ξ.prod η) (fun y (v : Ω × Λ) => L y v.2 * K y v.1) (d₂+d₁) (p₂+p₁) := by
  refine ⟨hK.word.product hL.word,fun y => ((hL.entries y).precompose measurable_snd).product
      ((hK.entries y).precompose measurable_fst),fun A =>
      complete_independent (hK.complete A) (hL.complete A),?_⟩
  intro F T S hs
  simp only [Pi.add_apply,sum_add_distrib]
  exact (hK.bill F T S hs).fresh (hL.bill F T S hs)
    (fun b y ω _ hx => hs.stable hK.word b y ω hx)

theorem Net.pull {f : Λ → Ω} (hK : Net J ends R ξ K d₁ p₁)
    (hf : MeasurePreserving f η ξ) :
    Net J ends R η (fun y w => K y (f w)) d₁ p₁ :=
  ⟨fun w => hK.word (f w),fun y => (hK.entries y).precompose hf.measurable,
    fun A => preserve_complete hf (hK.complete A),fun F T S hs => (hK.bill F T S hs).pull hf⟩

end Monitoring.Bond