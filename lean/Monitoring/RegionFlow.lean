import Monitoring.SiteFlow

/-! Products of the local gates and the two costs of a mark. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped Kronecker
variable {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem majorana_twice_commute (u v : Mode k) :
    Commute (doubledMajorana J u) (doubledMajorana J v) := by
  by_cases h : v = u
  · subst v
    exact Commute.refl _
  have e := concrete_relations (J:=J) u v
  rw [if_neg h,add_eq_zero_iff_eq_neg] at e
  rw [Commute,SemiconjBy,doubledMajorana,doubledMajorana,← mul_kronecker_mul,
    ← mul_kronecker_mul,e]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [kronecker_apply]

theorem site_commute (i j : Fin k) : Commute (siteG J i) (siteG J j) :=
  Commute.add_left
    (Commute.add_right (majorana_twice_commute _ _) (majorana_twice_commute _ _))
    (Commute.add_right (majorana_twice_commute _ _) (majorana_twice_commute _ _))

theorem flow_insert (z : ℂ) (i : Fin k) (R : Occ k) (hi : i ∉ R) :
    NormedSpace.exp ℂ (z • regionG J (insert i R)) =
      NormedSpace.exp ℂ (z • siteG J i) * NormedSpace.exp ℂ (z • regionG J R) := by
  have h : Commute (siteG J i) (regionG J R) := by
    unfold regionG
    apply Commute.sum_right
    intro j _
    exact site_commute i j
  have g : regionG J (insert i R) = siteG J i + regionG J R := sum_insert hi
  rw [g,smul_add]
  exact Matrix.exp_add_of_commute ℂ _ _ ((h.smul_left z).smul_right z)

theorem flow_quarter (R : Occ k) (X : Twin k J) :
    applyTwin (NormedSpace.exp ℂ (quarterAngle • regionG J R)) X = rotateSites R X := by
  induction R using Finset.induction_on with
  | empty => simp [regionG,applyTwin_one,rotate_nil]
  | @insert i R hi ih =>
    rw [flow_insert _ _ _ hi,applyTwin_mul,ih,rotate_step _ _ hi]
    exact site_quarter i _

theorem flow_real (t : ℝ) (l : List (Fin k)) (hl : l.Nodup) (X : Twin k J) :
    applyTwin (NormedSpace.exp ℂ ((t:ℂ) • regionG J l.toFinset)) X = boost t l X := by
  induction l with
  | nil => simp [regionG,applyTwin_one,boost]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons,flow_insert _ _ _ (by simpa using hl.1),applyTwin_mul,ih hl.2,boost]
    exact site_real t i _

theorem quarter_cost (R : Occ k) {s : Occ k} {X : Twin k J} (hX : prescribed s X) :
    schmidtSum (applyTwin (markedOp quarterAngle (regionG J R)) X) ≤
      2 * schmidtSum X := by
  rw [markedOp,applyTwin_sub,applyTwin_one,flow_quarter]
  exact quarter_mark_bound R hX

theorem real_cost (R : Occ k) (t : ℝ) (X : Twin k J) (h : ∀ j ∈ R, oddAt j X) :
    schmidtSum (applyTwin (markedOp t (regionG J R)) X) ≤
      2 * Real.exp (2 * |t| * R.card) * schmidtSum X := by
  have e := flow_real t R.toList R.nodup_toList X
  rw [toList_toFinset] at e
  rw [markedOp,applyTwin_sub,applyTwin_one,e]
  simpa only [length_toList] using boost_mark_bound t R.toList X (by simpa using h)

end Monitoring
