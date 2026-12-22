import Monitoring.MajoranaConservation

/-! Conserved blocks for arbitrary finite quadratic sums, products and limits. -/
noncomputable section
namespace Monitoring
open Matrix Finset Filter
open scoped Kronecker Topology
variable {D I T : Type*} [Fintype D] [DecidableEq D] {G : DoubleOp D}

def conserved (G : DoubleOp D) (K : Operator D) : Prop := Commute (K ⊗ₖ K) G

omit [DecidableEq D] in
theorem conserved_mul {X Y : Operator D} (hx : conserved G X) (hy : conserved G Y) :
    conserved G (X * Y) := by
  rw [conserved,mul_kronecker_mul]
  exact Commute.mul_left hx hy

theorem conserved_id (G : DoubleOp D) : conserved G (1 : Operator D) := by
  rw [conserved,one_kronecker_one]
  exact Commute.one_left _

theorem conserved_limit {l : Filter T} [l.NeBot] {X : T → Operator D}
    {K : Operator D} (hc : ∀ᶠ t in l, conserved G (X t))
    (h : Tendsto X l (𝓝 K)) : conserved G K := by
  have c : Continuous (fun Y : Operator D => Y ⊗ₖ Y) := by
    simp_rw [← copy_product]
    exact leftCopy_continuous.mul rightCopy_continuous
  have e := c.continuousAt.tendsto.comp h
  exact tendsto_nhds_unique_of_eventuallyEq (e.mul (tendsto_const_nhds (x:=G)))
    ((tendsto_const_nhds (x:=G)).mul e) hc

theorem copy_add (A B : Operator D) :
    copyGenerator (A+B) = copyGenerator A + copyGenerator B := by
  simp only [copyGenerator,map_add]
  abel

theorem copy_scale (a : ℂ) (A : Operator D) :
    copyGenerator (a • A) = a • copyGenerator A := by
  change (a • A) ⊗ₖ (1 : Operator D) + (1 : Operator D) ⊗ₖ (a • A) =
    a • (A ⊗ₖ (1 : Operator D) + (1 : Operator D) ⊗ₖ A)
  rw [smul_kronecker,kronecker_smul,smul_add]

theorem copy_sum (s : Finset T) (A : T → Operator D) :
    copyGenerator (∑ t ∈ s, A t) = ∑ t ∈ s, copyGenerator (A t) := by
  simp only [copyGenerator,map_sum,Finset.sum_add_distrib]

theorem conserved_exp {H : Operator D} (h : Commute (copyGenerator H) G) :
    conserved G (NormedSpace.exp ℂ H) := by
  rw [conserved,← copy_exp]
  exact h.exp_left ℂ

variable [DecidableEq I] {s : Finset I} {W : I → Operator D}

theorem outside_quadratic (hW : majoranaRelations W) {i j : I} (hi : i ∉ s) (hj : j ∉ s) :
    Commute (copyGenerator (W i * W j)) (blockG s W) := by
  unfold blockG
  apply Commute.sum_right
  intro l hl
  have h1 : l ≠ i := by rintro rfl; exact hi hl
  have h2 : l ≠ j := by rintro rfl; exact hj hl
  rw [Commute,SemiconjBy,← sub_eq_zero,copy_bracket,majorana_bracket,hW,hW,if_neg h2,if_neg h1]
  simp [crossPair]

theorem quadratic_conservation (hW : majoranaRelations W)
    (u : Finset T) (a : T → ℂ) (i j : T → I)
    (hs : ∀ t ∈ u, i t ∈ s ↔ j t ∈ s) :
    conserved (blockG s W)
      (NormedSpace.exp ℂ (∑ t ∈ u, a t • (W (i t) * W (j t)))) := by
  apply conserved_exp
  rw [copy_sum]
  apply Commute.sum_left
  intro t ht
  rw [copy_scale]
  by_cases e : i t ∈ s
  · exact (block_quadratic hW e ((hs t ht).mp e)).smul_left _
  · exact (outside_quadratic hW e (mt (hs t ht).mpr e)).smul_left _

end Monitoring
