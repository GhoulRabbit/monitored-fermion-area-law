import TwistProxy

/-! All positive Rényi orders and the von Neumann entropy on
arbitrary inputs with finite reference. The transient is linear in
the number of sites, with a dimension-independent decay rate. -/
noncomputable section
namespace Monitoring.Twist.Expansion
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {u a b α G : ℝ}
    (E : Expansion C H J K l) (D : Columns (m+n) M B F E.L.toFinset)

theorem entropy {Y : Matrix (Occ (m+n)) J ℂ}
    (hc : Sector.complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ θ : ℝ, |θ| = M*u/4 → E.prices D ξ θ a b)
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
  have h := E.bounds D hc ht eq hy hl hall hu ha hb prices
  refine (transfer_exponential hc ht hy hβ hβ' hr hr' h.1).trans ?_
  have he : 0 < 9*r := by positivity
  refine (add_le_add_right (proxy_moment hc ht hy hβ hβ'
    (fun P => (vacuum_all m n P _).le) he ?_ rows) _).trans_eq ?_
  · exact h.2.trans_eq (by dsimp [r]; ring)
  · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hr.le]
    ring

end Monitoring.Twist.Expansion