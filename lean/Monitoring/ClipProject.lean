import Monitoring.SchmidtTriangle

/-! A projection containing the ranges of two projections.
Its trace is at most the sum of their traces. The proof uses a
partial inverse and works in the presence of zero eigenvalues. -/
noncomputable section
namespace Monitoring.Clip
open Matrix
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]
  {P Q : Matrix D D ℂ}

def project (P : Matrix D D ℂ) : Prop := Pᴴ = P ∧ P * P = P

theorem project.compl (hp : project P) : project (1-P) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,hp.1]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp.2,sub_self,sub_zero]

omit [DecidableEq D] in
theorem project.pos (hp : project P) : P.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose P
  rwa [hp.1,hp.2] at h

omit [DecidableEq D] in
theorem project.sum (hp : project P) (hq : project Q) (he : P * Q = 0) :
    project (P+Q) := by
  have f := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hq.1,hp.1,conjTranspose_zero] at f
  constructor
  · rw [conjTranspose_add,hp.1,hq.1]
  · rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,hp.2,hq.2,he,f,zero_add,add_zero]

theorem project.trace_le (hp : project P) (hq : project Q) (he : P * Q = P) :
    P.trace.re ≤ Q.trace.re := by
  have e := positive_trace_mul hp.compl.pos hq.pos
  rw [Matrix.sub_mul,Matrix.one_mul,he,trace_sub,Complex.sub_re] at e
  exact sub_nonneg.mp e

theorem support (B : Matrix D D ℂ) :
    ∃ R : Matrix D D ℂ, Rᴴ = R ∧ project (B * Bᴴ * R) ∧
      (B * Bᴴ * R) * B = B ∧ project (Bᴴ * R * B) := by
  let A := B * Bᴴ
  obtain ⟨R,hR,h⟩ := partial_inverse (posSemidef_self_mul_conjTranspose B)
  change R * (A * A) = A at h
  have ha : Aᴴ = A := (posSemidef_self_mul_conjTranspose B).1.eq
  have k := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_mul,hR.1.eq,ha] at k
  have comm : R * A = A * R := by
    calc
      _ = R * (A * A * R) := congrArg (R * ·) k.symm
      _ = _ := by rw [← Matrix.mul_assoc R,h]
  have reg : A * R * A = A := by rw [← comm,Matrix.mul_assoc,h]
  have hs : A * R * B = B := by
    have e : (A * R - 1) * (B * Bᴴ) = 0 := by
      change (A * R - 1) * A = 0
      rw [Matrix.sub_mul,reg,Matrix.one_mul,sub_self]
    rw [mul_self_mul_conjTranspose_eq_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at e
    exact e
  refine ⟨R,hR.1.eq,⟨?_,?_⟩,hs,⟨?_,?_⟩⟩
  · change (A * R)ᴴ = A * R
    rw [conjTranspose_mul,hR.1.eq,ha,comm]
  · change A * R * (A * R) = A * R
    rw [← Matrix.mul_assoc,reg]
  · rw [conjTranspose_mul,conjTranspose_mul,hR.1.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  · calc
      _ = Bᴴ * R * (A * R * B) := by simp only [A,Matrix.mul_assoc]
      _ = _ := by rw [hs]

theorem projection_union (hp : project P) (hq : project Q) :
    ∃ Z : Matrix D D ℂ, project Z ∧ Z * P = P ∧ Z * Q = Q ∧
      Z.trace.re ≤ P.trace.re + Q.trace.re := by
  let B := (1-P) * Q
  have pb : P * B = 0 := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hp.2,sub_self,Matrix.zero_mul]
  have bq : B * Q = B := by rw [show B = (1-P)*Q from rfl,Matrix.mul_assoc,hq.2]
  obtain ⟨R,_,hf,hs,hg⟩ := support B
  let F := B * Bᴴ * R
  have pe : P * F = 0 := by
    unfold F
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pb,Matrix.zero_mul,Matrix.zero_mul]
  have ep := congrArg Matrix.conjTranspose pe
  rw [conjTranspose_mul,hf.1,hp.1,conjTranspose_zero] at ep
  have fq : F * Q = B := by
    change F * B = B at hs
    unfold B at hs
    rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,ep,sub_zero] at hs
    exact hs
  refine ⟨P+F,hp.sum hf pe,?_,?_,?_⟩
  · rw [Matrix.add_mul,hp.2,ep,add_zero]
  · rw [Matrix.add_mul,fq,show B = (1-P)*Q from rfl,Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
  · have t := hg.trace_le hq (by rw [Matrix.mul_assoc _ B Q,bq])
    rw [trace_add,Complex.add_re]
    unfold F
    rw [Matrix.mul_assoc B Bᴴ R,trace_mul_comm]
    exact add_le_add (le_refl _) t

end Monitoring.Clip
