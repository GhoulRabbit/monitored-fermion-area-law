import Monitoring.FormRight

/-! Creation operators detect the complete Gram matrix, including repeated eigenvalues. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
open scoped symmDiff
variable {k : ℕ}

def createSite (i : Fin k) : Mat k :=
  Matrix.of fun a b => if i ∈ a ∧ b = a.erase i then jwSign i a else 0

theorem createSite_mode (i : Fin k) :
    (2 : ℂ) • createSite i =
    chainMajorana (i,false) - Complex.I • chainMajorana (i,true) := by
  ext a b
  rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,majorana_entry,majorana_entry]
  by_cases h : i ∈ a
  · have e : a ∆ {i} = a.erase i := by
      ext j
      by_cases hh : j = i <;> simp [mem_symmDiff,hh,h]
    by_cases hb : b = a.erase i <;>
      simp [amplitude,siteSign,h,createSite,e,hb]
    ring_nf
    simp [Complex.I_sq]
    ring
  by_cases hb : b = a ∆ {i} <;>
    simp [amplitude,siteSign,h,createSite,hb]
  ring_nf
  simp [Complex.I_sq]

theorem sign_ne_zero (i : Fin k) (a : Occ k) : jwSign i a ≠ 0 := by
  simp [jwSign]

theorem mul_createSite (H : Mat k) (i : Fin k) (a b : Occ k) (hb : i ∉ b) :
    (H * createSite i) a b = H a (insert i b) * jwSign i (insert i b) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (insert i b)]
  · simp [createSite,hb]
  · intro c _ hc
    have hn : ¬(i ∈ c ∧ b = c.erase i) := by
      rintro ⟨hi,rfl⟩
      exact hc (insert_erase hi).symm
    simp [createSite,hn]
  simp

theorem createSite_mul (H : Mat k) (i : Fin k) (a b : Occ k) :
    (createSite i * H) a b = if i ∈ a then jwSign i a * H (a.erase i) b else 0 := by
  by_cases ha : i ∈ a <;> simp [Matrix.mul_apply,createSite,ha,ite_mul]

theorem create_zero {H : Mat k} {i : Fin k} {z : ℂ}
    (he : H * createSite i = z • (createSite i * H)) {a b : Occ k}
    (ha : i ∉ a) (hb : i ∈ b) : H a b = 0 := by
  have h := congrArg (fun D : Mat k => D a (b.erase i)) he
  change (H * createSite i) a (b.erase i) = (z • (createSite i * H)) a (b.erase i) at h
  rw [mul_createSite _ _ _ _ (by simp : i ∉ b.erase i),insert_erase hb,
    Matrix.smul_apply,createSite_mul,if_neg ha,smul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (sign_ne_zero i b)

theorem create_recursion {H : Mat k} {i : Fin k} {z : ℂ}
    (he : H * createSite i = z • (createSite i * H)) {a : Occ k}
    (ha : i ∉ a) : H (insert i a) (insert i a) = z * H a a := by
  apply mul_right_cancel₀ (sign_ne_zero i (insert i a))
  rw [← mul_createSite _ _ _ _ ha,he,Matrix.smul_apply,createSite_mul,if_pos (mem_insert_self _ _),
    erase_insert ha,smul_eq_mul]
  ring

theorem gram_of_creation {H : Mat k} (hs : Hᴴ = H) (z : Fin k → ℂ)
    (he : ∀ i, H * createSite i = z i • (createSite i * H)) :
    H = H ∅ ∅ • weight z := by
  have diag (a : Occ k) : H a a = H ∅ ∅ * ∏ i ∈ a, z i := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [create_recursion (he i) hi,ih,Finset.prod_insert hi]
      ring
  ext a b
  by_cases hab : a = b
  · subst b
    simpa [weight] using diag a
  rw [Matrix.smul_apply,weight,diagonal_apply_ne _ hab,smul_zero]
  by_cases h : b ⊆ a
  · have hn : ¬ a ⊆ b := fun ha => hab (Finset.Subset.antisymm ha h)
    obtain ⟨i,hi,hb⟩ := Finset.not_subset.mp hn
    have eq := create_zero (he i) hb hi
    calc
      H a b = Hᴴ a b := by rw [hs]
      _ = 0 := by simp [conjTranspose_apply,eq]
  obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp h
  exact create_zero (he i) ha hi

end Monitoring.Frame
