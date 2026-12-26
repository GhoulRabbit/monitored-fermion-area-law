import TwistFree

/-! An old odd site outside the updated block remains odd even if all
exterior labels were summed. Commutation with its generator suffices. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
open scoped symmDiff
variable {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem commute_odd {A : DoubleOp (Occ k × J)} {j : Fin k} {X : Twin k J}
    (h : Commute (siteG J j) A) (hx : oddAt j X) : oddAt j (applyTwin A X) := by
  have e : applyTwin (siteG J j) (applyTwin A (pairFlip j X)) =
      applyTwin A X + applyTwin A X := by
    rw [← applyTwin_mul,h.eq,applyTwin_mul,siteG_odd (pairOdd hx),pairFlip_square,
      two_smul ℂ X,applyTwin_lin]
  intro x y hn
  by_contra hj
  have g := congrArg (fun M : Twin k J => M x y) e
  simp only [siteG_action,if_neg hj,Matrix.add_apply] at g
  exact hn (by linear_combination -g/2)

theorem mask_stable (D s : Occ k) {j : Fin k} {X : Twin k J} (hx : oddAt j X) :
    oddAt j (applyTwin (mask J D s) X) := by
  intro x y hn
  apply hx
  intro h
  exact hn (by simp [mask_at,h])

theorem through_stable (D r s : Occ k) {j : Fin k} {X : Twin k J}
    {A : DoubleOp (Occ k × J)} (h : Commute (siteG J j) A) (hx : oddAt j X) :
    oddAt j (applyTwin (through D r s A) X) := by
  rw [through,applyTwin_mul,applyTwin_mul]
  exact mask_stable D r (commute_odd h (mask_stable D s hx))

theorem through_exposed (D r s T : Occ k) {X : Twin k J} {A : DoubleOp (Occ k × J)}
    (ha : ∀ j ∈ T, j ∉ D → Commute (siteG J j) A)
    (hx : oddOn (T \ D) X) :
    oddOn (exposed D r T) (applyTwin (through D r s A) X) := by
  intro j hj
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
  by_cases hd : j ∈ D
  · have hr := of_not_not fun he => hn (mem_sdiff.mpr ⟨hd,he⟩)
    exact through_odd D r s A X j (mem_inter.mpr ⟨hd,hr⟩)
  · exact through_stable D r s (ha j ht hd) (hx _ (mem_sdiff.mpr ⟨ht,hd⟩))

end Monitoring.Twist
