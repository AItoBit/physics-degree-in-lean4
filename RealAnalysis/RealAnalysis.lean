import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Real analysis for calculus and mechanics

All derivatives below are ordinary two-sided derivatives on the real line.
Integrals are oriented, so the endpoint order is unrestricted.
Sections refer to Calculus Volume 1 unless a different book is named.
-/

open Filter Topology
open scoped Interval
noncomputable section
namespace PhysicsDegree.RealAnalysis

/-! ## Sections 1.1–1.5. Functions and inverses -/

def affine (m c x : ℝ) : ℝ := m*x+c

theorem affineInjective (m c : ℝ) (hm : m ≠ 0) : Function.Injective (affine m c) := by
  intro x y h
  unfold affine at h
  exact mul_left_cancel₀ hm (add_right_cancel h)

theorem affineSurjective (m c : ℝ) (hm : m ≠ 0) : Function.Surjective (affine m c) := by
  intro y
  refine ⟨(y-c)/m, ?_⟩
  unfold affine
  field_simp
  <;> ring

theorem affineBijective (m c : ℝ) (hm : m ≠ 0) : Function.Bijective (affine m c) :=
  ⟨affineInjective m c hm, affineSurjective m c hm⟩

theorem affineComposition (a b c d : ℝ) :
    affine a b ∘ affine c d = affine (a*c) (a*d+b) := by
  funext x
  simp only [Function.comp_apply, affine]
  ring

theorem exponentialInverse (x : ℝ) : Real.log (Real.exp x) = x :=
  Real.log_exp x

theorem logarithmInverse (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x :=
  Real.exp_log hx

theorem unitCircle (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  rw [add_comm, Real.sin_sq_add_cos_sq]

/-! ## Sections 2.2–2.5. Limits and continuity -/

theorem limitAffine (a m c : ℝ) : Tendsto (affine m c) (𝓝 a) (𝓝 (m*a+c)) :=
  (show Continuous (affine m c) from (continuous_const.mul continuous_id).add continuous_const).continuousAt

theorem limitQuotient (f g : ℝ → ℝ) (a u v : ℝ)
    (hf : Tendsto f (𝓝 a) (𝓝 u)) (hg : Tendsto g (𝓝 a) (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun x => f x / g x) (𝓝 a) (𝓝 (u/v)) :=
  hf.div hg hv

theorem continuousQuadratic (a b c : ℝ) :
    Continuous (fun x : ℝ => a*x^2+b*x+c) :=
  ((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const

theorem limitQuadratic (a b c x : ℝ) :
    Tendsto (fun y : ℝ => a*y^2+b*y+c) (𝓝 x) (𝓝 (a*x^2+b*x+c)) :=
  (continuousQuadratic a b c).continuousAt

theorem limitUnique (f : ℝ → ℝ) (x u v : ℝ)
    (hu : Tendsto f (𝓝 x) (𝓝 u)) (hv : Tendsto f (𝓝 x) (𝓝 v)) : u = v :=
  tendsto_nhds_unique hu hv

/-! ## Sections 3.1–3.9. Differentiation laws -/

theorem slopeAffine (m c x : ℝ) : HasDerivAt (affine m c) m x := by
  change HasDerivAt (fun y : ℝ => m*y+c) m x
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul m).add_const c

theorem quadraticDerivative (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => a*y^2+b*y+c) (2*a*x+b) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul a).add
    ((hasDerivAt_id' x).const_mul b)).add_const c
  convert h using 1 <;> norm_num <;> ring

theorem derivativeUnique (f : ℝ → ℝ) (x u v : ℝ)
    (hu : HasDerivAt f u x) (hv : HasDerivAt f v x) : u = v :=
  hu.unique hv

theorem derivativeImpliesLimit (f : ℝ → ℝ) (x u : ℝ) (h : HasDerivAt f u x) :
    Tendsto f (𝓝 x) (𝓝 (f x)) := h.continuousAt

theorem productRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => f y*g y) (u*g x+f x*v) x := hf.mul hg

theorem quotientRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) (hne : g x ≠ 0) :
    HasDerivAt (fun y => f y/g y) ((u*g x-f x*v)/g x^2) x := hf.div hg hne

theorem chainRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u (g x)) (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => f (g y)) (u*v) x := hf.comp x hg

theorem exponentialGrowth (k x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k*t)) (Real.exp (k*x)*k) x := by
  simpa using ((hasDerivAt_id' x).const_mul k).exp

theorem oscillatoryDerivative (w x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (w*t)) (Real.cos (w*x)*w) x := by
  simpa using ((hasDerivAt_id' x).const_mul w).sin

/-! ## Sections 4.3 and 4.7. Global extrema -/

theorem completedSquare (a b c x : ℝ) :
    4*a*(a*x^2+b*x+c) = (2*a*x+b)^2 + (4*a*c-b^2) := by ring

theorem quadraticMinimum (a b c x : ℝ) (ha : 0 < a) :
    a*(-b/(2*a))^2 + b*(-b/(2*a)) + c ≤ a*x^2+b*x+c := by
  have hv : 2*a*(-b/(2*a))+b=0 := by field_simp <;> ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*a by linarith)
  rw [completedSquare, completedSquare, hv]
  nlinarith [sq_nonneg (2*a*x+b)]

theorem rectangleOptimum (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem rectangleEquality (a b : ℝ) : a*b = ((a+b)/2)^2 ↔ a=b := by
  constructor
  · intro h
    have hh : (a-b)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · rintro rfl
    ring

/-! ## Chapters 5 and 6. Oriented integrals and applications -/

theorem integratePower (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x^n) = (b^(n+1)-a^(n+1))/(n+1) := by
  exact integral_pow n

theorem integrateIdentity (a b : ℝ) :
    (∫ x in a..b, x) = (b^2-a^2)/2 := integral_id

theorem integrateExp (a b : ℝ) :
    (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a := integral_exp

theorem integrateSine (a b : ℝ) :
    (∫ x in a..b, Real.sin x) = Real.cos a - Real.cos b := integral_sin

theorem integrateCosine (a b : ℝ) :
    (∫ x in a..b, Real.cos x) = Real.sin b - Real.sin a := integral_cos

theorem springWork (k a b : ℝ) :
    (∫ x in a..b, (-k)*x) = k*a^2/2-k*b^2/2 := by
  rw [intervalIntegral.integral_const_mul, integrateIdentity]
  ring

theorem springWorkAdditive (k a b c : ℝ) :
    (∫ x in a..b, (-k)*x) + (∫ x in b..c, (-k)*x) = (∫ x in a..c, (-k)*x) := by
  rw [springWork, springWork, springWork]
  ring

/-! ## University Physics Volume 1, §§3.4 and 7.3 -/

def position (s u a t : ℝ) := s + u*t + a*t^2/2
def velocity (u a t : ℝ) := u + a*t

theorem positionDerivative (s u a t : ℝ) :
    HasDerivAt (position s u a) (velocity u a t) t := by
  have eq : position s u a = fun x => (a/2)*x^2+u*x+s := by
    funext x
    unfold position
    ring
  rw [eq]
  convert quadraticDerivative (a/2) u s t using 1
  unfold velocity
  ring

theorem velocityDerivative (u a t : ℝ) :
    HasDerivAt (velocity u a) a t := by
  have h : velocity u a = affine a u := by
    funext x
    exact add_comm u (a*x)
  rw [h]
  exact slopeAffine a u t

theorem velocitySquared (s u a t : ℝ) :
    (velocity u a t)^2-u^2 = 2*a*(position s u a t-s) := by
  unfold velocity position
  ring

theorem workEnergy (m s u a t : ℝ) :
    (m*a)*(position s u a t-s) = m*(velocity u a t)^2/2-m*u^2/2 := by
  have h := velocitySquared s u a t
  calc
    _ = m/2 * (2*a*(position s u a t-s)) := by ring
    _ = _ := by rw [← h]; ring

end PhysicsDegree.RealAnalysis

end
