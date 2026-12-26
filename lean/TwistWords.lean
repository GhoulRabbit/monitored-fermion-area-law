import TwistDegree

/-! An annihilation product at distinct sites is supported on exactly
one Clifford degree after rotation. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame Clip Sector
variable {k : ℕ}

theorem adjoint_create (i : Fin k) :
    (2 : ℂ) • (createSite i)ᴴ = chainMajorana (i,false) + Complex.I • chainMajorana (i,true) := by
  have h := congrArg Matrix.conjTranspose (createSite_mode i)
  simpa [conjTranspose_smul, chain_star, Complex.star_def, sub_eq_add_neg] using h

theorem prefix_degree (P : Oriented k) (l : List (Fin k)) (hl : l.Nodup)
    {W : Mat k} {B : Index k} (hu : W * Wᴴ = 1) (hw : signed B W)
    (hd : ∀ u ∈ B, u.1 ∉ l) :
    fixedDegree (B.card + l.length) P (W * wipe l) := by
  induction l generalizing W B with
  | nil =>
    rw [List.length_nil, Nat.add_zero, wipe, Matrix.mul_one]
    exact fun I => ⟨unit_coeff hu P I, signed_degree hw P I⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have child (b : Bool) :
        fixedDegree (B.card + (i :: l).length) P
          (W * chainMajorana (i,b) * wipe l) := by
      have hn : (i,b) ∉ B := fun h => hd (i,b) h (List.mem_cons_self)
      have hz : (W * chainMajorana (i,b)) * (W * chainMajorana (i,b))ᴴ = 1 := by
        rw [conjTranspose_mul, chain_star, Matrix.mul_assoc, ← Matrix.mul_assoc (chainMajorana _),
          cliff_square chain_relations, Matrix.one_mul, hu]
      have dh : ∀ u ∈ insert (i,b) B, u.1 ∉ l := by
        intro u h
        rcases Finset.mem_insert.mp h with rfl|hm
        · exact hl.1
        · exact fun e => hd _ hm (List.mem_cons_of_mem _ e)
      have ht := ih hl.2 hz (signed_add hn hw) dh
      rw [Finset.card_insert_of_not_mem hn] at ht
      rwa [show B.card + (i::l).length = B.card + 1 + l.length by simp; omega]
    apply fixed_mid (child false) (child true)
    rw [wipe, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.mul_smul,
      adjoint_create, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem erase_degree (P : Oriented k) (l : List (Fin k)) (hl : l.Nodup) :
    ∀ I, ‖coeff (eraseModes P l) I‖ ≤ 1 ∧
      (l.length ≠ I.card → coeff (eraseModes P l) I = 0) := by
  have hw : signed (∅ : Index k) 1 := by intro i; simp [signature]
  have hh := prefix_degree P l hl (show (1 : Mat k) * (1 : Mat k)ᴴ = 1 by simp) hw (by simp)
  simp only [Finset.card_empty, zero_add, Matrix.one_mul] at hh
  exact hh

end Monitoring.Twist
