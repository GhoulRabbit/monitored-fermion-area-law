import Monitoring.FormProduct

/-! A right Majorana frame for the positive Gram matrix determines a left frame. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

theorem second_frame {A V B T : Mat k} (ha : moves A) (hv : moves V)
    (ht : moves T) (hr : B * T = 1)
    (hg : (A * V)ᴴ * (A * V) = Bᴴ * B) :
    ∃ U : Mat k, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ moves U ∧ A * V = U * B := by
  let U := A * V * T
  have hi : T * B = 1 := Matrix.mul_eq_one_comm.mp hr
  have hu : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = Tᴴ * ((A * V)ᴴ * (A * V)) * T := by
        simp only [U,conjTranspose_mul,mul_assoc]
      _ = (B * T)ᴴ * (B * T) := by
        rw [hg]
        simp only [conjTranspose_mul,mul_assoc]
      _ = 1 := by rw [hr,conjTranspose_one,one_mul]
  exact ⟨U,Matrix.mul_eq_one_comm.mp hu,hu,(ha.mul hv).mul ht,
    by change A * V = A * V * T * B; rw [mul_assoc _ T B,hi,mul_one]⟩

theorem admits_of_right_frame {A V : Mat k} (ha : regular A)
    (hu : V * Vᴴ = 1) (hv : moves V) (r : Box k)
    (hr : ∀ i, (r i).val ≠ 0)
    (hg : (A * V)ᴴ * (A * V) =
        ((scale (rowsOf A) : ℂ) • occDiag r)ᴴ * ((scale (rowsOf A) : ℂ) • occDiag r)) :
    rowsOf A ∈ admits chainMajorana := by
  let s : ℂ := scale (rowsOf A)
  let z : Fin k → ℂ := fun i => (r i).val
  have hz : ∀ i, z i ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hr i)
  have hs : s ≠ 0 := by
    apply scale_ne
    intro he
    apply ha.1.ne_zero
    ext i j
    exact congrFun (congrFun he i) j
  let T := s⁻¹ • weight (fun i => (z i)⁻¹)
  have ht : moves T := moves_scale (weight_regular _ (fun i => inv_ne_zero (hz i))).2.1 _
  have hi : (s • occDiag r) * T = 1 := by
    change (s • weight z) * (s⁻¹ • weight (fun i => (z i)⁻¹)) = 1
    rw [smul_mul_assoc,mul_smul_comm,weight_inv z hz,smul_smul,mul_inv_cancel₀ hs,one_smul]
  obtain ⟨U,hl,hur,hm,he⟩ := second_frame ha.2.1 hv ht hi hg
  obtain ⟨p,hp⟩ := frames_of_moves hl hur hm
  obtain ⟨q,hq⟩ := frames_of_moves hu (Matrix.mul_eq_one_comm.mp hu) hv
  refine ⟨(p,q,r),?_⟩
  change A = s • (Matrix.of p.val.1 * occDiag r * (Matrix.of q.val.1)ᴴ)
  rw [hp,hq,← smul_mul_assoc,← mul_smul_comm,← he,mul_assoc,hu,mul_one]

end Monitoring.Frame
