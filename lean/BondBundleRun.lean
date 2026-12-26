import BondRefresh

/-! Move every mark to its own prescribed interface. Each matrix
estimate is only for a single layer with deterministic input.
No estimate on any longer product is assumed. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist MeasureTheory
open scoped Classical
variable {J Ω C : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}
    {B : ℕ → Ω → DoubleOp (Occ k × J)}

def runLayers (B : ℕ → Ω → DoubleOp (Occ k × J)) (X : Twin k J) : ℕ → Ω → Twin k J
  | 0 => fun _ => X
  | m+1 => fun ω => applyTwin (B m ω) (runLayers B X m ω)

def fresh (ξ η : ℕ → Measure Ω) (B : ℕ → Ω → DoubleOp (Occ k × J)) (m : ℕ) : Prop :=
  ∃ f : Ω × Ω → Ω, MeasurePreserving f ((ξ m).prod (η m)) (ξ (m+1)) ∧
    (∀ p, B m (f p) = B m p.2) ∧ ∀ i < m, ∀ p, B i (f p) = B i p.1

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem run_meet (X : Twin k J) (f : Ω × Ω → Ω) (m : ℕ)
    (hf : ∀ i < m, ∀ p, B i (f p) = B i p.1) (p : Ω × Ω) :
    runLayers B X m (f p) = runLayers B X m p.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runLayers,hf m (by omega),ih (fun i hi => hf i (by omega))]

variable [DecidableEq C] [IsProbabilityMeasure (ξ 0)] [∀ m, SFinite (ξ m)] [∀ m, SFinite (η m)]

theorem run_marks (X : Twin k J) (hX : schmidtSum X ≤ 1)
    (t : Finset C) (L : List C) (hl : L.Nodup) (ht : t ⊆ L.toFinset)
    (R : ℕ → C → Occ k) (q : C → ℕ) (a : ℕ → ℝ) (θ : ℝ)
    (N : ℕ) (hq : ∀ c ∈ t, q c ≤ N)
    (hf : ∀ m < N, fresh ξ η B m)
    (hp : ∀ m < N, 0 ≤ a m ∧ entrywise (B m) ∧
      ∀ Y, recordPrice (η m) (fun ω => applyTwin (B m ω) Y) (a m * schmidtSum Y))
    (hm : ∀ m < N, ∀ ω, ∀ c ∈ t,
        travels (regionG J (R (m+1) c)) (regionG J (R m c)) (B m ω))
    (ho : ∀ m ≤ N, ∀ ω, ∀ c ∈ t, oddOn (R m c) (runLayers B X m ω)) :
    recordPrice (ξ N) (fun ω => applyTwin (bundle J θ (R N) t L) (runLayers B X N ω))
      ((∏ c ∈ t, markFactor θ (R (q c) c)) * ∏ m ∈ range N, a m) := by
  induction N generalizing t with
  | zero =>
    have h0 : recordPrice (ξ 0) (runLayers B X 0) 1 :=
      ⟨constant_entries X,integrable_const (μ:=ξ 0) (schmidtSum X),by simpa [runLayers] using hX⟩
    have h := bundle_price θ (R 0) t L hl ht h0 (ho 0 le_rfl)
    rw [prod_congr (s₂:=t) rfl (fun c hc =>
      congrArg (fun j => markFactor θ (R j c)) (Nat.eq_zero_of_le_zero (hq c hc)))]
    simpa only [range_zero,prod_empty] using h
  | succ m ih =>
    let u := t.filter (fun c => q c ≤ m)
    let v := t.filter (fun c => m < q c)
    have hu : u ⊆ t := filter_subset _ _
    have hv : v ⊆ t := filter_subset _ _
    have hd : Disjoint v u := disjoint_left.mpr fun _ h1 h2 =>
      (not_lt_of_ge (mem_filter.mp h2).2) (mem_filter.mp h1).2
    have he : v ∪ u = t := by
      ext c
      simp only [v,u,mem_union,mem_filter]
      constructor
      · exact fun h => h.elim And.left And.left
      exact fun h => (lt_or_ge m (q c)).imp (And.intro h) (And.intro h)
    have prior := ih u (hu.trans ht) (fun _ hc => (mem_filter.mp hc).2)
      (fun i hi => hf i (by omega)) (fun i hi => hp i (by omega))
      (fun i hi ω _ hc => hm i (by omega) ω _ (hu hc))
      (fun i hi ω _ hc => ho i (by omega) ω _ (hu hc))
    obtain ⟨f,hmf,hb,hg⟩ := hf m (by omega)
    obtain ⟨ha,hB,hp'⟩ := hp m (by omega)
    have next := refresh_marks (B:=B m) (R:=R (m+1)) hmf (run_meet X f m hg) hb
      hl (hv.trans ht) hd prior ha hB hp' (fun ω _ hc => hm m (by omega) ω _ (hu hc))
      (fun ω _ hc => ho (m+1) le_rfl ω _ (hv hc))
    rw [he] at next
    have hs : ∀ c ∈ v, q c = m+1 := by
      intro c hc
      have h1 := (mem_filter.mp hc).2
      have h2 := hq c (hv hc)
      omega
    have hs' : (∏ c ∈ t, markFactor θ (R (q c) c)) =
        (∏ c ∈ v, markFactor θ (R (m+1) c)) * ∏ c ∈ u, markFactor θ (R (q c) c) := by
      rw [← he,prod_union hd]
      congr 1
      exact prod_congr rfl fun c hc => by rw [hs c hc]
    rw [hs',prod_range_succ]
    convert next using 1
    ring

end Monitoring.Bond
