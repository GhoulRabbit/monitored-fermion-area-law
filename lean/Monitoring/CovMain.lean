import Monitoring.CovShannon
import Monitoring.CovOrder

/-! Conditional entropy bound across an occupation cut. The hypotheses
involve the record matrices and the actual input, not a comparison state. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {s : Ω → ℝ} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b T H : ℝ}

theorem area_of_rows {a : ℝ} (hl : 0 < m+n) (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (ha : amplified ξ K T) (hT : 0 < T)
    (hy : probabilityWeight Y = 1) (hp : 0 < a)
    (rows : (∫ ω, boundary m n (min a (1/2)) (K ω * Y)
      ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ 2*H) :
    (∫ ω, observed m n a (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient (min a (1/2)) * H + (prefactor (min a (1/2)) + 6) *
        ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^(min a (1/2)) := by
  letI := hc.probability hy
  obtain ⟨hs,u,ht,eq⟩ := measurable_majorana_form hc.1 hn
  have hz : entrywise (fun ω => block m n (K ω * Y)) := by
    intro i j
    exact (hc.1.product (constant_entries Y)) (merge m n (i,j.1)) j.2
  refine (integrated_order (ξ:=bornMeasure ξ (fun ω => K ω * Y)) hp hz).trans ?_
  exact input_bound hs hl hc ht eq ha hT hy (lt_min hp (by norm_num))
    (min_le_right _ _) (fun P => (vacuum_all m n P _).le) rows

end Monitoring.Covariance
