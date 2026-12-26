import BondMultiInitial

/-! The earlier instrument is integrated in the reference measure.
All conditioning on nonzero likelihood is discharged by homogeneity. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset Frame Clip Sector Covariance Approximation MeasureTheory Filter
open scoped Classical
variable {k m n : ℕ} {Ω Λ R : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype R]
    {ξ : Measure Ω} {η : Measure Λ} {K : Ω → Mat (m+n)} {A : Λ → Mat (m+n)}
    {b L : ℝ} {Y : Matrix (Occ (m+n)) R ℂ}

theorem complete_weight (ha : Sector.complete η A) (hy : probabilityWeight Y = 1) :
    Integrable (fun z => probabilityWeight (A z * Y)) η ∧
      (∫ z, probabilityWeight (A z * Y) ∂η) = 1 := by
  have a := ha.value (Y * Yᴴ)
  have he : Monitoring.mass A (Y * Yᴴ) = fun z => probabilityWeight (A z * Y) := by
    funext z
    simp only [Monitoring.mass,probabilityWeight,conjTranspose_mul,Matrix.mul_assoc]
  rwa [he,← probabilityWeight,hy] at a

theorem prepend_entropy [SFinite η] [SFinite ξ] (ha : Sector.complete η A)
    (hk : Sector.complete ξ K) (hb : 0 < b) (hu : b ≤ 1/2)
    (h : ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
      (∫ ω, observed m n b (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ L)
    (hy : probabilityWeight Y = 1) :
    (∫ p, observed m n b (K p.2 * A p.1) Y
      ∂bornMeasure (η.prod ξ) (fun p => K p.2 * A p.1 * Y)) ≤ L := by
  have hc := Refine.complete_prod ha hk
  haveI := hc.probability hy
  have hm := hc.1.product (constant_entries Y)
  have hi : Integrable (fun p : Λ × Ω => observed m n b (K p.2 * A p.1) Y)
      (bornMeasure (η.prod ξ) (fun p => K p.2 * A p.1 * Y)) := by
    apply entropy_integrable hb hu
    intro i j
    exact hm (merge m n (i,j.1)) j.2
  let f := fun p : Λ × Ω => observed m n b (K p.2 * A p.1) Y
  let g := fun p : Λ × Ω => entropyMass (m:=m) (n:=n) b (K p.2 * A p.1) Y
  have hg : Integrable g (η.prod ξ) :=
    ((born_equiv hm f _).mp ⟨hi,le_rfl⟩).1
  suffices (∫ p, g p ∂η.prod ξ) ≤ L from ((born_equiv hm f _).mpr ⟨hg,this⟩).2
  rw [integral_prod _ hg]
  have hw := complete_weight ha hy
  calc
    _ ≤ ∫ z, probabilityWeight (A z * Y) * L ∂η := by
      apply integral_mono hg.integral_prod_left (hw.1.mul_const _)
      intro z
      simp only [g,entropyMass,observed,Matrix.mul_assoc]
      exact unnormalized_estimate hk hb hu h (A z * Y)
    _ = L := by rw [integral_mul_const,hw.2,one_mul]

theorem prepend_order [SFinite η] [SFinite ξ] (ha : Sector.complete η A)
    (hk : Sector.complete ξ K) {a : ℝ} (hb : 0 < a)
    (h : ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
      (∫ ω, observed m n (min a (1/2)) (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ L)
    (hy : probabilityWeight Y = 1) :
    (∫ p, observed m n a (K p.2 * A p.1) Y
      ∂bornMeasure (η.prod ξ) (fun p => K p.2 * A p.1 * Y)) ≤ L := by
  have hc := Refine.complete_prod ha hk
  haveI := hc.probability hy
  have hm : entrywise (fun p : Λ × Ω => Clip.block m n (K p.2 * A p.1 * Y)) :=
    fun i j => (hc.1.product (constant_entries Y)) (merge m n (i,j.1)) j.2
  exact (integrated_order hb hm).trans
    (prepend_entropy ha hk (lt_min hb (by norm_num)) (min_le_right _ _) h hy)

end Monitoring.Bond
