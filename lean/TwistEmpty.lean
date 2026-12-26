import TwistOrigin

/-! No estimate on the empty family is needed. Reassembling every
unmarked history recovers the physical instrument on both copies. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset Frame Clip Sector
open scoped Kronecker
variable {k : ℕ} {Ω J C H : Type*} [MeasurableSpace Ω] [DecidableEq J] [Fintype J]
    {ξ : Measure Ω} {K : Ω → Mat k} {l : List (Fin k)}

theorem twin_price (hk : Sector.complete ξ K) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (pairOp J (K ω)) X) (schmidtSum X) := by
  have h : vectorBound ξ (fun ω => onFirst J (K ω)) 1 := hk.bound.vector.spectator
  refine ⟨?_,?_⟩
  · simp only [pairOp,applyTwin_kron]
    exact (h.1.product (constant_entries X)).product h.1.transpose
  · simpa only [pairOp,one_mul] using instrument_twin h X

variable [DecidableEq C]

theorem no_marks {D : Type*} [Fintype D] [DecidableEq D]
    (T : C → Operator D) (L : List C) : chosenProduct T ∅ L = 1 := by
  induction L with
  | nil => rfl
  | cons _ _ h => simp [chosenProduct,h]

namespace Expansion
variable (E : Expansion C H J K l)

omit [MeasurableSpace Ω] in
theorem empty_vector (X : Twin k J) (θ : ℂ) (ω : Ω) :
    groupedVector E.R E.L E.S E.p E.s θ E.U X ∅ ω = applyTwin (pairOp J (K ω)) X := by
  simp [groupedVector,no_marks,E.he]

theorem empty_price (hk : Sector.complete ξ K) (X : Twin k J) (θ : ℂ) :
    recordPrice ξ (groupedVector E.R E.L E.S E.p E.s θ E.U X ∅) (schmidtSum X) := by
  rw [show groupedVector E.R E.L E.S E.p E.s θ E.U X ∅ =
      (fun ω => applyTwin (pairOp J (K ω)) X) from funext (E.empty_vector X θ)]
  exact twin_price hk X

variable {M : ℕ} {B F : Type*} [Fintype F] (D : Columns k M B F E.L.toFinset)
    {θ a b : ℝ}

theorem prices_nonempty (hk : Sector.complete ξ K)
    (hp : ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
      ∀ t ∈ supported E.L E.S E.p, t.Nonempty →
        recordPrice ξ (groupedVector E.R E.L E.S E.p E.s θ E.U (join X Y) t)
          (∏ c ∈ t, D.price θ a b c)) :
    E.prices D ξ θ a b := by
  intro X Y hx hy t ht
  rcases t.eq_empty_or_nonempty with rfl | h
  · rw [prod_empty]
    simpa only [join_unit hx hy] using E.empty_price hk (join X Y) (θ : ℂ)
  · exact hp X Y hx hy t ht h

end Expansion
end Monitoring.Twist
