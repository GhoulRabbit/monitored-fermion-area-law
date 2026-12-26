import BondParityMixed

/-! Sitewise covariance of a whole analytic block gives a selection
rule for each nonzero marked term. Conjugating the input by a local
parity flips the sign of every incident bond parameter. -/
noncomputable section
namespace Monitoring.Bond
open Function Finset
variable {I D Ω : Type*} [DecidableEq I] {i : I}
    {F : (I → ℂ) → Ω → Operator D} {g : ℂ} {v : I → Bool}
    {T : Operator D →ₗ[ℂ] Operator D}

def toggled (v : I → Bool) (x : I → ℂ) (i : I) := character (v i) * x i

theorem toggled_update (v : I → Bool) (x : I → ℂ) (i : I) (z : ℂ) :
    toggled v (update x i z) = update (toggled v x) i (character (v i)*z) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [toggled]
  simp [toggled,update_of_ne h]

def Covariant (T : Operator D →ₗ[ℂ] Operator D) (v : I → Bool)
    (F : (I → ℂ) → Ω → Operator D) (g : ℂ) :=
  ∀ x ω, T (F x ω) = g • F (toggled v x) ω

def edgeSign (v : I → Bool) (i : I) (b : Bool) := if v i then character b else (1:ℂ)

theorem Covariant.mark (h : Covariant T v F g) (i : I) (b : Bool) :
    Covariant T v (markedEdge i b F) (g * edgeSign v i b) := by
  intro x ω
  simp only [markedEdge,parityBond,map_smul,map_add,map_sub,h _ _,toggled_update]
  ext j k
  cases e : v i <;> cases b <;>
    simp [edgeSign,character,e,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply] <;>
      ring

def signOf (v : I → Bool) (s : Finset I) (l : List I) :=
  ∏ i ∈ l.toFinset, edgeSign v i (decide (i ∈ s))

theorem Covariant.mixed_parity (h : Covariant T v F g) (s : Finset I)
    {l : List I} (hl : l.Nodup) :
    Covariant T v (byParity s l F) (g * signOf v s l) := by
  induction l generalizing g F with
  | nil => simpa [byParity,signOf] using h
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [byParity,signOf,List.toFinset_cons,prod_insert (by simpa using hl.1),← mul_assoc]
    exact ih (h.mark _ _) hl.2

theorem Covariant.selection (h : Covariant T v F g) (s : Finset I)
    {l : List I} (hl : l.Nodup) (ω : Ω) (P : Operator D →ₗ[ℂ] Operator D) {g' : ℂ}
    (hp : ∀ X, P (T X) = g' • P X)
    (hne : P (byParity s l F 0 ω) ≠ 0) : g' = g * signOf v s l := by
  have he := h.mixed_parity s hl 0 ω
  have hz : toggled v 0 = 0 := by ext i; simp [toggled]
  have he' := congrArg P he
  rw [hp,hz,map_smul] at he'
  exact (smul_left_injective ℂ hne) he'

end Monitoring.Bond