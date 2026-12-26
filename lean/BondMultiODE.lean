import BondMultiSite
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Scalar comparison for mixed rotations. The even part has zero
initial derivative, so the bound involves a hyperbolic cosine.
Its Gaussian average has no per-step prefactor. -/
noncomputable section
namespace Monitoring.Bond
open Real MeasureTheory

variable {f g h : ℝ → ℝ} {c : ℝ}

theorem ode_nonpos (df : ∀ t, HasDerivAt f (g t) t) (hf : f 0 ≤ 0)
    (hg : ∀ t, 0 ≤ t → g t ≤ c * f t) (t : ℝ) (ht : 0 ≤ t) : f t ≤ 0 := by
  have he (x : ℝ) : HasDerivAt (fun u => exp (-c*u)) (exp (-c*x)*(-c)) x := by
    simpa using (((hasDerivAt_id' x).const_mul (-c)).exp)
  have hd (x : ℝ) : HasDerivAt (fun u => f u * exp (-c*u))
      ((g x - c*f x)*exp (-c*x)) x := by
    convert (df x).mul (he x) using 1
    ring
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    ((continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hg x (interior_subset hx))) (exp_pos _).le)
  have hh := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h' : f t * exp (-c*t) ≤ 0 := hh.trans (by simpa using hf)
  exact nonpos_of_mul_nonpos_left h' (exp_pos _)

theorem ode_first (df : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, g t ≤ c * f t) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ exp (c*t)*f 0 := by
  apply sub_nonpos.mp
  refine ode_nonpos (f:=fun x => f x - exp (c*x)*f 0)
    (g:=fun x => g x - exp (c*x)*c*f 0) (c:=c) ?_ (by simp) ?_ t ht
  · intro x
    have he : HasDerivAt (fun u => exp (c*u)) (exp (c*x)*c) x := by
      simpa using (((hasDerivAt_id' x).const_mul c).exp)
    exact (df x).sub (he.mul_const _)
  intro x _
  dsimp only
  linarith [hg x]

theorem ode_second (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t)
    (hg : g 0 = 0) (hf0 : f 0 = 0)
    (hh : ∀ t, h t ≤ c^2 * f t) (t : ℝ) (ht : 0 ≤ t) : f t ≤ 0 := by
  refine ode_nonpos df hf0.le (c:=c) ?_ t ht
  intro u hu
  apply sub_nonpos.mp
  refine ode_nonpos (f:=fun x => g x - c*f x) (g:=fun x => h x - c*g x)
    (c:=-c) (fun x => (dg x).sub ((df x).const_mul c)) (by simp [hg,hf0]) ?_ u hu
  intro x _
  dsimp only
  linarith [hh x]

theorem ode_even (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t)
    (hh : ∀ t, h t ≤ c^2 * f t) (t : ℝ) :
    f t + f (-t) ≤ (exp (c*t) + exp (c*(-t))) * f 0 := by
  have he (u a : ℝ) : HasDerivAt (fun v => exp (a*v)) (exp (a*u)*a) u := by
    simpa using (((hasDerivAt_id' u).const_mul a).exp)
  let m := fun x => exp (c*x)+exp (-c*x)
  let m' := fun x => exp (c*x)*c + exp (-c*x)*(-c)
  have dm (x) : HasDerivAt m (m' x) x := (he x c).add (he x (-c))
  have dm' (x) : HasDerivAt m' (c^2*m x) x := by
    convert ((he x c).mul_const c).add ((he x (-c)).mul_const (-c)) using 1
    dsimp [m]
    ring
  have main (u : ℝ) (hu : 0 ≤ u) : f u + f (-u) ≤ m u * f 0 := by
    apply sub_nonpos.mp
    refine ode_second (f:=fun x => f x + f (-x) - m x*f 0)
      (g:=fun x => g x - g (-x) - m' x*f 0)
      (h:=fun x => h x + h (-x) - c^2*m x*f 0) (c:=c) ?_ ?_ ?_ ?_ ?_ u hu
    · intro x
      have hn : HasDerivAt (fun u => f (-u)) (-g (-x)) x := by
        simpa [Function.comp_def] using (df (-x)).comp x (hasDerivAt_id' x).neg
      simpa only [sub_eq_add_neg] using ((df x).add hn).sub ((dm x).mul_const (f 0))
    · intro x
      have hn : HasDerivAt (fun u => g (-u)) (-h (-x)) x := by
        simpa [Function.comp_def] using (dg (-x)).comp x (hasDerivAt_id' x).neg
      simpa only [sub_neg_eq_add] using ((dg x).sub hn).sub ((dm' x).mul_const (f 0))
    · simp [m']
    · simp [m]; ring
    · intro x
      dsimp only
      linarith [hh x,hh (-x)]
  rcases le_total 0 t with ht|ht
  · simpa only [m,neg_mul,mul_neg] using main t ht
  simpa only [m,neg_mul,mul_neg,neg_neg,add_comm] using main (-t) (neg_nonneg.mpr ht)

end Monitoring.Bond