import Monitoring.CovParity
import Monitoring.CovGram
import Monitoring.CovShift

/-! The projected Majorana equation on a single column, split at the cut. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


def takeLeft (m n : ℕ) (v : Mode (m+n) → ℂ) : Mode m → ℂ := fun a => v (left m n a)
def takeRight (m n : ℕ) (v : Mode (m+n) → ℂ) : Mode n → ℂ := fun a => v (right m n a)
def extend (m n : ℕ) (v : Mode m → ℂ) (a : Mode (m+n)) : ℂ :=
  ∑ i, if left m n i = a then v i else 0

theorem take_left (m n : ℕ) (v : Mode m → ℂ) :
    takeLeft m n (extend m n v) = v := by
  funext i
  simp [takeLeft,extend]

theorem take_right (m n : ℕ) (v : Mode m → ℂ) :
    takeRight m n (extend m n v) = 0 := by
  funext i
  simp [takeRight,extend,ranges]

theorem extend_conj (m n : ℕ) (v : Mode m → ℂ) :
    extend m n (star v) = star (extend m n v) := by
  funext a
  simp [extend,star_sum,apply_ite (starRingEnd ℂ)]

theorem lin_scale (v : Mode k → ℂ) (c : ℂ) : lin (c • v) = c • lin v := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem lin_minus (v : Mode k → ℂ) : lin (-v) = -(lin v) := by
  simp [lin,sum_neg_distrib]

theorem slab_lin (P : Oriented (m+n)) (v : Mode (m+n) → ℂ) :
    slab m n (lin v * reference P) () =
      lin (takeLeft m n v) * state m n P +
        occupationParity m * (state m n P * (lin (takeRight m n v))ᵀ) := by
  have ref : slab m n (reference P) () = state m n P := by
    ext a b
    simp [reference,emptyState,state,slab,Matrix.mul_apply]
  have e : slab m n (lin v * reference P) () =
      ∑ i : Mode (m+n), v i • slab m n (chainMajorana i * reference P) () := by
    ext a b
    simp only [slab,lin,Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
      Matrix.smul_apply,of_apply]
  rw [e,mode_sum m n]
  simp only [left_slab,right_slab,ref,takeLeft,takeRight,lin,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,transpose_sum,transpose_smul]
  rfl

theorem extension_sum (A : Coeff (m+n)) (v : Mode m → ℂ) (i : Mode (m+n)) :
    (A *ᵥ extend m n v) i = ∑ j, A i (left m n j) * v j := by
  simp only [Matrix.mulVec,dotProduct,extend,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

def leak (m n : ℕ) (P : Oriented (m+n)) (v : Mode m → ℂ) :=
  takeRight m n (projection P *ᵥ extend m n v)

theorem left_projection (P : Oriented (m+n)) (v : Mode m → ℂ) :
    takeLeft m n (projection P *ᵥ extend m n v) = part m n P *ᵥ v := by
  funext i
  exact extension_sum _ _ _

theorem leak_star (P : Oriented (m+n)) (v : Mode m → ℂ) :
    leak m n P (star v) = -star (leak m n P v) := by
  have g : star (projection P *ᵥ extend m n v) =
      star (extend m n v) - projection P *ᵥ star (extend m n v) := by
    rw [star_mulVec,(hermitian P).eq,← mulVec_transpose,mirror,sub_mulVec,one_mulVec]
  funext i
  have h := congrFun g (right m n i)
  simp only [Pi.star_apply,Pi.sub_apply,show extend m n v (right m n i) = 0 from
    congrFun (take_right m n v) i,star_zero,zero_sub] at h
  simp only [leak,takeRight,extend_conj,Pi.neg_apply,Pi.star_apply,h,neg_neg]

theorem column_equation (P : Oriented (m+n)) {v : Mode m → ℂ} {q : ℝ}
    (he : part m n P *ᵥ v = (q:ℂ) • v) :
    ((1-q:ℝ):ℂ) • (lin v * state m n P) =
      occupationParity m * (state m n P * (lin (leak m n P v))ᵀ) := by
  have h := congrArg (fun M => slab m n M ()) (project_lin P (extend m n v))
  simp only [slab_lin,left_projection,he,take_left,take_right,lin_scale,Matrix.smul_mul,
    show lin (0 : Mode n → ℂ) = 0 by simp [lin],transpose_zero,Matrix.mul_zero,add_zero] at h
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  exact sub_eq_of_eq_add' h.symm

end Monitoring.Covariance
