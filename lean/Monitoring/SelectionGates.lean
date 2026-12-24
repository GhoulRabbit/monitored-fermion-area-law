import Monitoring.SelectionProducts

/-! The two-dimensional Majorana action of a regular local readout. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
open scoped symmDiff

variable {k : ℕ}

theorem majorana_entry (u : Mode k) (I J : Occ k) :
    chainMajorana u I J = if J = I ∆ {u.1} then amplitude u I else 0 := by
  simp [chainMajorana,majorana,flipCopy]

theorem offsite (i j : Fin k) (h : i ≠ j) (a b : ℂ) (c : Bool) :
    twoValues i a b * chainMajorana (j,c) =
    chainMajorana (j,c) * twoValues i a b := by
  ext I J
  rw [twoValues,diagonal_mul,mul_diagonal,majorana_entry]
  by_cases e : J = I ∆ {j}
  · subst J
    have u : i ∈ I ∆ {j} ↔ i ∈ I := by simp [mem_symmDiff,h]
    simp only [if_true,u]
    exact mul_comm _ _
  simp [e]

theorem combine_coeff (x y : ℂ) :
    (x+y)/2 + (x-y)*Complex.I/2*(-Complex.I) = x ∧
    (x+y)/2 + (x-y)*Complex.I/2*Complex.I = y := by
  constructor <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem readout_mix (i : Fin k) (c : Bool) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, twoValues i a b * chainMajorana (i,c) =
      (α • chainMajorana (i,false) + β • chainMajorana (i,true)) * twoValues i a b := by
  let x := a * (if c then -Complex.I else 1) / b
  let y := b * (if c then Complex.I else 1) / a
  let α := (x+y)/2
  let β := (x-y)*Complex.I/2
  have he : (α + β*(-Complex.I))*b = a * (if c then -Complex.I else 1) :=
    (congrArg (· * b) (combine_coeff x y).1).trans (div_mul_cancel₀ _ hb)
  have hf : (α + β*Complex.I)*a = b * (if c then Complex.I else 1) :=
    (congrArg (· * a) (combine_coeff x y).2).trans (div_mul_cancel₀ _ ha)
  refine ⟨α,β,?_⟩
  ext I J
  rw [twoValues,diagonal_mul,mul_diagonal,add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [majorana_entry,smul_eq_mul]
  by_cases h : J = I ∆ {i}
  · subst J
    by_cases hi : i ∈ I
    · cases c <;> simp [amplitude,siteSign,hi,mem_symmDiff] at he hf ⊢ <;>
        linear_combination -(jwSign i I) * hf
    · cases c <;> simp [amplitude,siteSign,hi,mem_symmDiff] at he hf ⊢ <;>
        linear_combination -(jwSign i I) * he
  simp [h]

def modes (k : ℕ) : Submodule ℂ (Operator (Occ k)) :=
  Submodule.span ℂ (Set.range (chainMajorana (k := k)))

theorem mode_mem (u : Mode k) : chainMajorana u ∈ modes k :=
  Submodule.subset_span ⟨u,rfl⟩

def moves (D : Operator (Occ k)) : Prop :=
  ∀ X ∈ modes k, ∃ Y ∈ modes k, D * X = Y * D

theorem moves_of_generators {D : Operator (Occ k)}
    (h : ∀ u, ∃ Y ∈ modes k, D * chainMajorana u = Y * D) : moves D := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact h u
  | zero => exact ⟨0,(modes k).zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨a+b,(modes k).add_mem ha hb,by rw [mul_add,ea,eb,add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨a,ha,ea⟩ := hx
    exact ⟨c • a,(modes k).smul_mem c ha,by rw [mul_smul_comm,ea,smul_mul_assoc]⟩

theorem readout_moves (i : Fin k) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    moves (twoValues i a b) := by
  apply moves_of_generators
  rintro ⟨j,c⟩
  by_cases h : i = j
  · subst j
    obtain ⟨α,β,eq⟩ := readout_mix i c ha hb
    exact ⟨_,(modes k).add_mem ((modes k).smul_mem α (mode_mem (i,false)))
      ((modes k).smul_mem β (mode_mem (i,true))),eq⟩
  exact ⟨_,mode_mem (j,c),offsite i j h a b c⟩

theorem moves.mul {A B : Operator (Occ k)} (ha : moves A) (hb : moves B) : moves (A*B) := by
  intro X hX
  obtain ⟨Y,hY,e⟩ := hb X hX
  obtain ⟨Z,hZ,f⟩ := ha Y hY
  exact ⟨Z,hZ,by rw [mul_assoc,e,← mul_assoc,f,mul_assoc]⟩

end Monitoring.Frame
