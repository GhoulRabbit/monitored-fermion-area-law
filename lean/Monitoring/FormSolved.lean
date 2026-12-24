import Monitoring.FormFan

/-! Single-operator normal form and its measurable limit for quadratic words. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset Module MeasureTheory Set Filter Topology
variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

theorem paired_spectrum_all (k : ℕ) : paired_spectrum k := by
  intro R hr
  have hd : 2*k ≤ finrank ℂ (⊤ : PlaneSpace k) := by
    rw [finrank_top]
    simp [CVec,Mode,finrank_pi,mul_comm]
  obtain ⟨P,a,hP,ho,he⟩ := orthogonal_planes hr k ⊤ (by constructor <;> simp) hd
  let X : Axes k := fun i j => (P i.1 i.2 j).re
  have ex (i : Fin k) (b : Bool) (j : Mode k) : (X (i,b) j : ℂ) = P i b j :=
    Complex.conj_eq_iff_re.mp (show star (P i b j) = P i b j from congrFun (hP i b).2 j)
  let r : Box k := fun i => ⟨Real.sqrt (a i),Real.sqrt_nonneg _,
    by simpa using Real.sqrt_le_sqrt (he i).2.1⟩
  refine ⟨X,r,?_,fun i => (Real.sqrt_pos.2 (he i).1).ne',?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul,ex,Prod.mk.injEq,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero]
    exact ho i b j c
  intro i
  have e : pairVector X i = polar (P i false) (P i true) := by
    funext j
    simp [pairVector,polar,ex]
  have g : ((r i).val : ℂ)^2 = (a i : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact congrArg (fun v : ℝ => (v : ℂ)) (Real.sq_sqrt (he i).1.le)
  rw [e,g]
  exact (he i).2.2

theorem majorana_normal_form (k : ℕ) : normalized_form_problem k :=
  normal_form_of_pairs (paired_spectrum_all k)

theorem measurable_quadratic_normal_form
    {F : ℕ → Ω → RecordRows k} {K : Ω → Mat k}
    (hk : entrywise K) (hm : ∀ n, AEStronglyMeasurable (F n) ξ)
    (hw : ∀ n, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
      (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ F n ω = rowsOf (runWord w 0))
    (hc : Tendsto (fun n => eLpNorm (F n - (fun ω => rowsOf (K ω))) 2 ξ) atTop (𝓝 0)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) :=
  measurable_quadratic_limit (majorana_normal_form k) hk hm hw hc

end Monitoring.Frame
