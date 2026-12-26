import BondSingleLayer

/-! From independent physical slabs, pointwise conservation and
single-layer prices to the simultaneous marked-family bound. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier
open scoped Classical Kronecker
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
    [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}

theorem restricted_entries {m : ℕ} (he : ∀ y, entrywise (U m y)) :
    entrywise (restricted J ends A U t g m) := by
  unfold restricted slice
  apply through_entries
  apply parity_entries
  intro y _ i j
  simp only [bondPair,pairOp,onFirst,kronecker_apply]
  exact ((he _ _ _).mul measurable_const).mul ((he _ _ _).mul measurable_const)

variable [NeZero k] {x h ν a : ℝ}

theorem layer_nonneg (hr : 1 < reduced x) (m : ℕ) :
    0 ≤ layerCharge ends x h ν a t m := by
  apply prod_nonneg
  intro c _
  apply prod_nonneg
  intro i _
  unfold localCharge
  exact mul_nonneg (signed_nonneg hr (by unfold adjusted; positivity) (Real.exp_pos _).le
    (by norm_num) _) (by positivity)

variable [IsProbabilityMeasure (ξ 0)] [∀ m, SFinite (ξ m)] [∀ m, SFinite (η m)]

set_option maxHeartbeats 550000 in
theorem price_bundle (hR : 1 < reduced x) (hj : joined g) (ht : t ⊆ marks ends univ g)
    (hp : layerPrice J ends A U n η x h ν a)
    (hg : g ∈ (tape J A U n).live) (htn : t.Nonempty)
    (he : ∀ m ≤ n, ∀ y, entrywise (U m y))
    (hi : independentLayers ξ η U n)
    (hr : ∀ m ≤ n, regionRule J ends (U m))
    (L : List (Key n k I)) (hl : L.Nodup) (hs : t ⊆ L.toFinset)
    (q : Key n k I → Fin (n+1+1))
    (θ : ℝ) (X : Twin k J) (hx : schmidtSum X ≤ 1) :
    recordPrice (ξ (n+1)) (fun ω => applyTwin (bundle J θ (finalSites univ) t L)
        (applyTwin (series (restricted J ends A U t g) n ω) X))
      ((∏ c ∈ t, markFactor θ (cutOf c (q c))) *
        ∏ c ∈ t, ∏ b ∈ (decode ends c).1, localCharge Tile.used Tile.odd x h ν a b) := by
  have hx' : schmidtSum (initial t g X) ≤ 1 := (mask_price _ _ _).trans hx
  have hm (m : ℕ) (hm : m < n+1) (ω : Ω) (c : Key n k I) (hc : c ∈ t) :
      travels (regionG J (faceAt (m+1) c)) (regionG J (faceAt m c))
        (restricted J ends A U t g m ω) := by
    let j : Fin (n+1) := ⟨m,hm⟩
    change travels (regionG J (faceAt j.succ.val c)) (regionG J (faceAt j.castSucc.val c)) _
    rw [face_eq,face_eq]
    exact travels_slice hj ht hc j (hr _ (by omega)) ω
  have hr' := run_marks (B:=restricted J ends A U t g) (ξ:=ξ) (η:=η)
    (initial t g X) hx' t L hl hs faceAt (fun c => (q c).val)
    (layerCharge ends x h ν a t) θ (n+1) (fun c _ => Nat.le_of_lt_succ (q c).isLt)
    (fun _ hm => hi.restricted hm)
    (fun m hm => ⟨layer_nonneg hR m,restricted_entries (he _ (by omega)),
      hp g hg t ht htn m (by omega)⟩) hm
    (fun m hm ω _ hc => run_odd ends A U hj ht X m hm ω hc)
  simpa only [face_last,face_eq,run_eq,layer_product] using hr'

end Monitoring.Bond
