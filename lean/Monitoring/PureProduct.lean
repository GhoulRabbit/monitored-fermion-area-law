import Monitoring.PureFrame

/-! Products of possibly singular Majorana normal forms are again
admissible. A common real parameter regularizes all vanishing factors. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

open Filter Topology

def approximable (A : Mat k) : Prop :=
  ∃ f : ℝ → Mat k, Continuous f ∧ f 0 = A ∧ ∀ t, t ≠ 0 → regular (f t)

theorem approximable.of_regular {A : Mat k} (h : regular A) : approximable A :=
  ⟨fun _ => A,continuous_const,rfl,fun _ _ => h⟩

theorem approximable.mul {A B : Mat k} (ha : approximable A) (hb : approximable B) :
    approximable (A * B) := by
  obtain ⟨f,hf,h0,hr⟩ := ha
  obtain ⟨g,hg,g0,gr⟩ := hb
  exact ⟨fun t => f t * g t,hf.matrix_mul hg,by simp only [h0,g0],
    fun t ht => (hr t ht).mul (gr t ht)⟩

theorem approximable.smul {A : Mat k} (ha : approximable A) (s : ℂ) :
    approximable (s • A) := by
  obtain ⟨f,hf,h0,hr⟩ := ha
  exact ⟨fun t => regularize s t • f t,(regularize_cont s).smul hf,
    by simp only [regularize_zero,h0],fun t ht => regular_scalar (hr t ht) (regularize_ne s ht)⟩

theorem approx_diagonal (r : Fin k → ℂ) : approximable (Frame.weight r) := by
  refine ⟨fun t => Frame.weight (fun j => regularize (r j) t),?_,by simp,
    fun _ ht => weight_regular _ (fun _ => regularize_ne _ ht)⟩
  apply continuous_matrix
  intro I J
  by_cases h : I = J
  · subst J
    simp only [Frame.weight,diagonal_apply_eq]
    exact continuous_finset_prod _ fun j _ => regularize_cont _
  simp only [Frame.weight,diagonal_apply_ne _ h]
  exact continuous_const

theorem approximable.mem {A : Mat k} (h : approximable A) :
    rowsOf A ∈ closure (admits chainMajorana) := by
  obtain ⟨f,hf,rfl,hr⟩ := h
  have hc : Continuous (fun t => rowsOf (f t)) :=
    continuous_pi fun i => continuous_pi fun j => hf.matrix_elem i j
  apply isClosed_closure.mem_of_tendsto (hc.continuousWithinAt (x:=0) (s:={0}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact subset_closure (majorana_normal_form k (f t) (hr t ht))

theorem approx_iff (A : Mat k) :
    approximable A ↔ rowsOf A ∈ closure (admits chainMajorana) := by
  refine ⟨approximable.mem,fun h => ?_⟩
  obtain ⟨g,_,eq⟩ := normal_selection (chainMajorana (k:=k))
  have he : A = (scale (rowsOf A) : ℂ) • normal chainMajorana (g (rowsOf A)) :=
    eq (rowsOf A) h
  rw [he]
  let t := g (rowsOf A)
  exact (((approximable.of_regular (regular_frame t.1)).mul
    (approx_diagonal (fun j => ((t.2.2 j).val : ℂ)))).mul
      (approximable.of_regular (regular_adjoint (regular_frame t.2.1)))).smul _

end Monitoring.Pure
