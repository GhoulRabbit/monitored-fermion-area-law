import BondMultiClock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Each layer uses one coordinate of a genuine product measure.
Its own record law is embedded on the diagonal only when it is
regarded as a measure on the full sample space. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier ProbabilityTheory
open scoped Classical
variable {k N : ℕ} {I : Type*} [DecidableEq I]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {U : ℕ → (I → ℂ) → Ω → Mat k}

def liftLayer (N : ℕ) (K : ℕ → (I → ℂ) → Ω → Mat k)
    (r : ℕ) (u : I → ℂ) (ω : Fin (N+1) → Ω) :=
  K r u (ω ⟨min r N,by omega⟩)

def prefixLaw (N : ℕ) (η : ℕ → Measure Ω) (d : Ω) (r : ℕ) :=
  Measure.pi (fun i : Fin (N+1) => if i.val < r then η i.val else Measure.dirac d)

def recordLaw (N : ℕ) (η : ℕ → Measure Ω) (r : ℕ) :=
  (η r).map (fun x (_ : Fin (N+1)) => x)

theorem eval_diagonal (ξ : Measure Ω) (i : Fin (N+1)) :
    MeasurePreserving (fun v : Fin (N+1) → Ω => v i)
      (ξ.map (fun x (_ : Fin (N+1)) => x)) ξ := by
  refine ⟨measurable_pi_apply _,?_⟩
  have hd : Measurable (fun x : Ω => fun _ : Fin (N+1) => x) :=
    measurable_pi_lambda _ (fun _ => measurable_id)
  rw [Measure.map_map (measurable_pi_apply i) hd]
  exact Measure.map_id

theorem clockLayer.diagonal (hk : clockLayer ends ξ K h ν a) (i : Fin (N+1)) :
    clockLayer ends (ξ.map (fun x (_ : Fin (N+1)) => x)) (fun y v => K y (v i)) h ν a := by
  obtain ⟨hm,Λ,_,ρ,κ,clock,H,ℓ,L,hρ,hκ,rfl,hc,he,hE,hp⟩ := hk
  let f := fun x : Ω => fun _ : Fin (N+1) => x
  have hf : Measurable f := measurable_pi_lambda _ (fun _ => measurable_id)
  refine ⟨fun y j l => (hm y j l).comp (measurable_pi_apply i),
    Λ,_,ρ,κ.map f,(fun v => clock (v i)),H,ℓ,(fun z y v => L z y (v i)),hρ,?_,
    Measure.map_comp ρ κ hf,?_,fun y v => he y (v i),hE,?_⟩
  · intro z
    rw [Kernel.map_apply _ hf]
    haveI : SFinite (κ z) := hκ z
    infer_instance
  · intro z
    rw [Kernel.map_apply _ hf]
    exact (eval_diagonal (κ z) i).quasiMeasurePreserving.ae (hc z)
  intro z
  rw [Kernel.map_apply _ hf]
  obtain ⟨d,v,p,hL,hd,hv,hs⟩ := hp z
  exact ⟨d,v,p,hL.pull (eval_diagonal (κ z) i),hd,hv,hs⟩

theorem clockLayer.lift {r : ℕ} (hk : clockLayer ends (η r) (U r) h ν a) (N : ℕ) :
    clockLayer ends (recordLaw N η r) (liftLayer N U r) h ν a :=
  hk.diagonal ⟨min r N,by omega⟩

instance recordLaw_sfinite [∀ i, SFinite (η i)] (N r : ℕ) :
    SFinite (recordLaw N η r) := by
  unfold recordLaw
  infer_instance

instance prefixLaw_finite [∀ i, SigmaFinite (η i)] (N r : ℕ) (d : Ω) :
    SigmaFinite (prefixLaw N η d r) := by
  haveI : ∀ i : Fin (N+1), SigmaFinite (if i.val < r then η i.val else Measure.dirac d) := by
    intro i
    split <;> infer_instance
  unfold prefixLaw
  infer_instance

instance prefixLaw_zero (N : ℕ) (d : Ω) :
    IsProbabilityMeasure (prefixLaw N η d 0) := by
  simp only [prefixLaw,Nat.not_lt_zero,if_false]
  infer_instance

theorem prefixLaw_full (N : ℕ) (η : ℕ → Measure Ω) (d : Ω) :
    prefixLaw N η d (N+1) = Measure.pi (fun i : Fin (N+1) => η i.val) := by
  simp only [prefixLaw,Fin.isLt,if_true]

end Monitoring.Bond
