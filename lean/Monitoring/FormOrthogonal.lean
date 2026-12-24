import Monitoring.FormCoefficients

/-! From span preservation by a unitary to the compact frame in the selection lemma. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

theorem frame_generators {U : Mat k} (hl : U * Uᴴ = 1) (h : moves U) :
    ∃ R : Rows (Mode k) ℝ, ∀ i, U * chainMajorana i * Uᴴ = lin (fun j => R i j) := by
  have aux (i : Mode k) : ∃ r : Mode k → ℝ,
      U * chainMajorana i * Uᴴ = lin (fun j => r j) := by
    obtain ⟨Y,hy,e⟩ := h _ (mode_mem i)
    apply real_coords
    · rw [e,mul_assoc,hl,mul_one]
      exact hy
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,chain_star,mul_assoc]
  choose R hr using aux
  exact ⟨R,hr⟩

theorem conjugate_car {U : Mat k} (hl : U * Uᴴ = 1) (hr : Uᴴ * U = 1)
    (i j : Mode k) :
    U * chainMajorana i * Uᴴ * (U * chainMajorana j * Uᴴ) +
      U * chainMajorana j * Uᴴ * (U * chainMajorana i * Uᴴ) =
      if j = i then (1 + 1 : Mat k) else 0 := by
  have m (X Y : Mat k) : U * X * Uᴴ * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hr,Matrix.one_mul]
  rw [m,m,← Matrix.add_mul,← Matrix.mul_add,chain_relations]
  split_ifs <;> simp [Matrix.mul_add,Matrix.add_mul,hl]

theorem frames_of_moves {U : Mat k} (hl : U * Uᴴ = 1) (hr : Uᴴ * U = 1)
    (h : moves U) :
    ∃ p : ↥(frames (chainMajorana (k := k))), Matrix.of p.val.1 = U := by
  obtain ⟨R,hR⟩ := frame_generators hl h
  have ho : R ∈ unitSet (Mode k) ℝ := by
    show Matrix.of R * (Matrix.of R)ᴴ = 1
    ext i j
    have he := conjugate_car hl hr i j
    rw [hR i,hR j,car_lin] at he
    have hh : (∑ a, (R i a : ℂ) * (R j a : ℂ)) = if j = i then 1 else 0 := by
      apply smul_two_inj (k := k)
      rw [he]
      split_ifs <;> simp
    apply Complex.ofReal_injective
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa only [Matrix.of_apply,conjTranspose_apply,star_trivial,Complex.ofReal_sum,
      Complex.ofReal_mul,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      eq_comm] using hh
  refine ⟨⟨(rowsOf U,R),⟨⟨hl,ho⟩,?_⟩⟩,rfl⟩
  intro i
  change U * chainMajorana i * Uᴴ = mix chainMajorana R i
  rw [hR i]
  ext a b
  simp [lin,Matrix.sum_apply,mix]

end Monitoring.Frame
