import TwistConverges
import LimitMain
import TwistArrival

/-! All positive Rényi orders and the von Neumann entropy on
arbitrary inputs with finite reference. The transient is linear in
the number of sites, with a dimension-independent decay rate. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω J : Type*} [MeasurableSpace Ω]
    [DecidableEq J] [Fintype J] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {u α G : ℝ}

theorem entropy_of_costs {Y : Matrix (Occ (m+n)) J ℂ}
    (hc : Sector.complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u)
    (costs : ∀ θ : ℝ, |θ| = M*u/4 →
      realCost ξ K J l θ (exp (2*((m+n:ℕ):ℝ)*exp (-(M:ℝ)*u/6)^3)))
    (rows : (∫ ω, boundary m n (min α (1/2)) (K ω * Y)
      ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*G) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*u/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * G + ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  intro β r
  letI := hc.probability hy
  obtain ⟨_,t,ht,eq⟩ := measurable_majorana_form hc.1 hn
  have hz : entrywise (fun ω => block m n (K ω * Y)) := by
    intro i j
    exact (hc.1.product (constant_entries Y)) (merge m n (i,j.1)) j.2
  refine (integrated_order (ξ:=bornMeasure ξ (fun ω => K ω * Y)) hp hz).trans ?_
  have hβ : 0 < β := lt_min hp (by norm_num)
  have hβ' : β ≤ 1/2 := min_le_right _ _
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (by
    have hh : 0 ≤ (M:ℝ)*u := by positivity
    linarith)
  have hp' : |(M:ℝ)*u/4| = M*u/4 := abs_of_nonneg (by positivity)
  have hn' : |-((M:ℝ)*u/4)| = M*u/4 := (abs_neg _).trans hp'
  have h := occupations hc ht eq hy hl hall (costs _ hp') (costs _ hn') hr hr'
    (by rw [← Real.exp_nat_mul]; congr 1; ring)
  refine (transfer_exponential hc ht hy hβ hβ' hr hr' h.1).trans ?_
  have he : 0 < 9*r := by positivity
  refine (add_le_add_right (proxy_moment hc ht hy hβ hβ'
    (fun P => (vacuum_all m n P _).le) he ?_ rows) _).trans_eq ?_
  · exact h.2.trans_eq (by dsimp [r]; ring)
  · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hr.le]
    ring

end Monitoring.Twist
end

noncomputable section
namespace Monitoring.Approximation
open Components Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {u a b α T z q : ℝ}
    {Z : ℕ → Ω → Mat (m+n)}

theorem converges.marked {Y : Matrix (Occ (m+n)) J ℂ} {C' F' : Type*} [Fintype F'] [Inhabited F']
    (h : converges ξ Z K) (hc : Sector.complete ξ K) (hz' : ∀ j, entrywise (Z j))
    (hn : ∀ j, ∀ᵐ ω ∂ξ, rowsOf (Z j ω) ∈ closure (admits chainMajorana))
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ j, ∀ θ : ℝ, |θ| = M*u/4 → (E j).prices (D j) ξ θ a b)
    (hd : Discounts z q) (ht : 0 ≤ T) (hz : z < 1)
    (sites : ∀ j i, spatial C' F' ξ (fun ω => Z j ω * Y) z q T i) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*u/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * (z^exponent β / (1-z^exponent β) + m * T^exponent β) +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hβ : 0 < min α (1/2) := lt_min hp (by norm_num)
  have costs (θ : ℝ) (ht' : |θ| = M*u/4) :=
    h.real_cost hc.1 hz' (exp_pos _).le
      (fun j => (E j).cost (D j) hl hu ha hb ht' (prices j _ ht'))
  exact (entropy_of_costs hc (h.normal hn) hy hp hl hall hu costs
    (h.cut hc hz' hy hβ hd ht sites)).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (charge_le m (Real.rpow_nonneg hd.z0 _)
        (Real.rpow_lt_one hd.z0 hz (exponent_mem hβ).1)
        (Real.rpow_nonneg ht _)) (coefficient_pos hβ).le) le_rfl)

theorem grid.marked {Y : Matrix (Occ (m+n)) J ℂ} {C' F' : Type*} [Fintype F'] [Inhabited F']
    (h : grid ξ Z K) (hk : entrywise K) (hc : ∀ j, Sector.complete ξ (Z j))
    (hw : words ξ Z)
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ j, ∀ θ : ℝ, |θ| = M*u/4 → (E j).prices (D j) ξ θ a b)
    (hd : Discounts z q) (ht : 0 ≤ T) (hz : z < 1)
    (sites : ∀ j i, spatial C' F' ξ (fun ω => Z j ω * Y) z q T i) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*u/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * (z^exponent β / (1-z^exponent β) + m * T^exponent β) +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hz' := fun j => (hc j).1
  exact (h.strong.in_measure hz' hk).marked (h.strong.complete hc hk) hz' hw.normal
    E D hy hp hl hall hu ha hb prices hd ht hz sites

def signedScale := Real.log (21/20)

def signedDiscount : ℝ := 20/21

theorem signedScale_pos : 0 < signedScale := Real.log_pos (by norm_num)

theorem signedDiscount_eq : signedDiscount = Real.exp (-signedScale) := by
  rw [signedScale,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<21/20)]
  norm_num [signedDiscount]

theorem grid.signed {Y : Matrix (Occ (m+n)) J ℂ} {C' F' : Type*} [Fintype F'] [Inhabited F']
    (h : grid ξ Z K) (hk : entrywise K) (hc : ∀ j, Sector.complete ξ (Z j))
    (hw : words ξ Z)
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (layers : ∀ j, (E j).layers (D j) ξ signedScale signedScale)
    (sites : ∀ j i, spatial C' F' ξ (fun ω => Z j ω * Y) signedDiscount signedDiscount (signedDiscount^M) i) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*signedScale/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * (signedDiscount^exponent β / (1-signedDiscount^exponent β) + m * (signedDiscount^M)^exponent β) +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hd : Discounts signedDiscount signedDiscount := by
    constructor <;> norm_num [signedDiscount]
  exact h.marked hk hc hw E D hy hp hl hall signedScale_pos.le le_rfl le_rfl
    (fun j θ _ => (E j).of_layers (D j) (hc j) (layers j) θ)
    hd (pow_nonneg hd.q0 M) (by norm_num [signedDiscount]) sites

end Monitoring.Approximation