import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Applications.Rates

/-! ### 4.1 Related rates
All velocities are signed in the coordinate system of the question.
The scalar formulas below are derived for arbitrary differentiable paths.
-/

def radial (x y vx vy : ℝ) := (x * vx + y * vy) / Real.sqrt (x^2 + y^2)
def angular (x y vx vy : ℝ) := (x * vy - y * vx) / (x^2 + y^2)
def cubicRate (c x v : ℝ) := 3 * c * x^2 * v
def squareRate (c x v : ℝ) := 2 * c * x * v

theorem radial_derivative {x y : ℝ → ℝ} {t u v : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) (h : x t ^ 2 + y t ^ 2 ≠ 0) :
    HasDerivAt (fun s => Real.sqrt (x s ^ 2 + y s ^ 2)) (radial (x t) (y t) u v) t := by
  apply (((hx.pow 2).add (hy.pow 2)).sqrt h).congr_deriv
  unfold radial
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem angular_derivative {x y : ℝ → ℝ} {t u v : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) (h : x t ≠ 0) :
    HasDerivAt (fun s => Real.arctan (y s / x s)) (angular (x t) (y t) u v) t := by
  apply ((Real.hasDerivAt_arctan _).comp t (hy.div hx h)).congr_deriv
  unfold angular
  simp only [Pi.div_apply]
  have hp : 0 < x t ^ 2 + y t ^ 2 := by positivity
  field_simp
  <;> ring

theorem cubic_derivative {x : ℝ → ℝ} {t v : ℝ} (c : ℝ) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => c * x s ^ 3) (cubicRate c (x t) v) t := by
  apply ((hx.pow 3).const_mul c).congr_deriv
  unfold cubicRate
  ring

theorem square_derivative {x : ℝ → ℝ} {t v : ℝ} (c : ℝ) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => c * x s ^ 2) (squareRate c (x t) v) t := by
  apply ((hx.pow 2).const_mul c).congr_deriv
  unfold squareRate
  ring

def capRate (h v : ℝ) := π * (20*h - h^2) * v

theorem cap_derivative {x : ℝ → ℝ} {t v : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => π * (10 * x s ^ 2 - x s ^ 3 / 3)) (capRate (x t) v) t := by
  apply ((((hx.pow 2).const_mul 10).sub ((hx.pow 3).div_const 3)).const_mul π).congr_deriv
  unfold capRate
  ring

theorem example1 (v : ℝ) (h : cubicRate (4*π/3) 3 v = 2) : v = 1/(18*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem checkpoint1 (v : ℝ) (h : cubicRate (4*π/3) 6 v = 2) : v = 1/(72*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem example2 : radial 3000 4000 600 0 = 360 := by
  unfold radial
  rw [show (3000:ℝ)^2 + 4000^2 = 5000^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem checkpoint2 (v : ℝ) (h : radial 3000 4000 v 0 = 300) : v = 500 := by
  unfold radial at h
  rw [show (3000:ℝ)^2 + 4000^2 = 5000^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  linarith

theorem example3 : angular 5000 1000 0 600 = 3/26 := by
  norm_num [angular]

theorem checkpoint3 : angular 4000 2000 0 500 = 1/10 := by
  norm_num [angular]

theorem example4 (v : ℝ) (h : cubicRate (π/12) (1/2) v = -3/100) : v = -12/(25*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem checkpoint4 (v : ℝ) (h : cubicRate (π/12) (1/4) v = -3/100) : v = -48/(25*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem exercise1 : squareRate 1 1 4 = 8 := by
  norm_num [squareRate]

theorem exercise2 (v : ℝ) (h : squareRate 2 (-2) v = -1) : v = 1/8 := by
  unfold squareRate at h
  linarith

theorem exercise3 (z w : ℝ) (hz : z^2 = 1^2 + 3^2) (h : 2*z*w = 2*1*4 + 2*3*3) : w = 13/z := by
  apply (eq_div_iff (by intro he; rw [he] at hz; norm_num at hz)).2
  linarith

theorem exercise4 {x y : ℝ → ℝ} {t : ℝ} (hx : HasDerivAt x (1/2) t) (hy : HasDerivAt y (-11/10) t) (a : x t = 20) (b : y t = 50) : HasDerivAt (fun s => x s * y s / (x s + y s)) (81/490) t := by
  apply ((hx.mul hy).div (hx.add hy) (by change x t + y t ≠ 0; rw [a,b]; norm_num)).congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply, a,b]
  norm_num

theorem exercise5 (v : ℝ) (h : 5*v + (5*Real.sqrt 3)*(-2) = 0) : v = 2*Real.sqrt 3 := by
  linarith

theorem exercise6 (v : ℝ) (h : (20-5)*(-1) + 20*v = 0) : v = 3/4 := by
  linarith

theorem exercise7 : radial 30 40 (-250) (-300) = -390 := by
  unfold radial
  rw [show (30:ℝ)^2 + 40^2 = 50^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem exercise8 : radial 4 3 16 12 = 20 := by
  unfold radial
  rw [show (4:ℝ)^2 + 3^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem exercise9 : radial 12 5 (-110) 0 = -1320/13 := by
  unfold radial
  rw [show (12:ℝ)^2 + 5^2 = 13^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem exercise10 : (10:ℝ)/(10-6)*3 = 15/2 := by
  norm_num <;> ring

theorem exercise11 : (10:ℝ)/(10-6)*3 - 3 = 9/2 := by
  norm_num <;> ring

theorem exercise12 : -(5:ℝ)*40*2/(40-10)^2 = -4/9 := by
  norm_num <;> ring

theorem exercise13 : -(5:ℝ)*40*(-2)/(40-10)^2 = 4/9 := by
  norm_num <;> ring

theorem exercise14 : radial 50 125 10 25 = Real.sqrt 725 := by
  unfold radial
  rw [show (50:ℝ)^2 + 125^2 = 5^2 * 725 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  apply (div_eq_iff (by positivity)).2
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 725 by norm_num)]

theorem exercise15 : radial (10*((60-30)/25)) 60 10 25 = 1620/Real.sqrt 3744 := by
  norm_num [radial]

theorem exercise16 : cubicRate 1 4 (1/2) = 24 := by
  norm_num [cubicRate]

theorem exercise17 (v : ℝ) (h : cubicRate 1 2 v = -10) : v = -5/6 := by
  unfold cubicRate at h
  linarith

theorem exercise18 : squareRate π 5 2 = 20*π := by
  unfold squareRate
  ring

theorem exercise19 : squareRate (4*π) 10 (-3) = -240*π := by
  unfold squareRate
  ring

theorem exercise20 : cubicRate (4*π/3) 20 1 = 1600*π := by
  unfold cubicRate
  ring

theorem exercise21 (r : ℝ) (hr : 0 ≤ r) (h : cubicRate (4*π/3) r 9 = 9) : r = 1/(2*Real.sqrt π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  have hs : (r*(2*Real.sqrt π))^2 = 1 := by rw [mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]; linarith
  nlinarith [show 0 ≤ r*(2*Real.sqrt π) by positivity]

theorem exercise22 : ((-1:ℝ)*22 + 10*5)/2 = 14 := by
  norm_num <;> ring

theorem exercise23 : 3*5/2 * Real.cos (π/6) * (1/10) = 3*Real.sqrt 3/8 := by
  rw [Real.cos_pi_div_six]
  ring

theorem exercise24 (b v : ℝ) (a : b*4/2 = 20) (h : (v*4+b*2)/2 = 4) : v = -3 := by
  linarith

theorem exercise25 (v : ℝ) (h : cubicRate (π*(5/16)^2/3) 10 v = -10) : v = -128/(125*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem exercise26 (v : ℝ) (h : cubicRate (π*(5/16)^2/3) 10 v = -10) : squareRate (π*(5/16)^2) 10 v = -2 := by
  unfold cubicRate at h
  unfold squareRate
  linarith

theorem exercise27 : cubicRate (π*(5/16)^2/3) 8 (-3/12) = -25*π/16 := by
  unfold cubicRate
  ring

theorem exercise28 (v : ℝ) (h : π*1^2*v = -1) : v = -1/π := by
  apply (eq_div_iff Real.pi_pos.ne').2
  linarith

theorem exercise29 : π*2^2*(-10/100) = -2*π/5 := by
  ring

theorem exercise30 (v : ℝ) (h : squareRate (10*(3/4)/2) 1 v = 5) : v = 2/3 := by
  unfold squareRate at h
  linarith

theorem exercise31 (v : ℝ) (h : cubicRate ((4/12)^2/3) 2 v = 2/3) : v = 3/2 := by
  unfold cubicRate at h
  linarith

theorem exercise32 (v : ℝ) (h : capRate 5 v = 25) : v = 1/(3*π) := by
  unfold capRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem exercise33 (v : ℝ) (h : capRate 1 v = 25) : v = 25/(19*π) := by
  unfold capRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem exercise34 : capRate 2 (1/12) = 3*π := by
  unfold capRate
  ring

theorem exercise35 (v : ℝ) (h : cubicRate (π*3^2/3) 5 v = 10) : v = 2/(45*π) := by
  unfold cubicRate at h
  apply (eq_div_iff (by positivity)).2
  linarith

theorem exercise36 : cubicRate (π*3^2/3) 5 (4/12) = 75*π := by
  unfold cubicRate
  ring

theorem exercise37 : angular 9 40 10 0 = -400/1681 := by
  norm_num [angular]

theorem exercise38 : angular 40 30 0 20 = 8/25 := by
  norm_num [angular]

theorem exercise39 (v : ℝ) (h : angular 4 2 0 v = 10*(2*π)) : v = 100*π := by
  unfold angular at h
  linarith

theorem exercise40 (v : ℝ) (h : angular 4 1 0 v = 10*(2*π)) : v = 85*π := by
  unfold angular at h
  linarith

theorem exercise41 : angular 20 10 (-2) 10 = 11/25 := by
  norm_num [angular]

theorem exercise42 : radial 150 48 75 24 = Real.sqrt 6201 := by
  unfold radial
  rw [show (150:ℝ)^2 + 48^2 = 2^2 * 6201 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  apply (div_eq_iff (by positivity)).2
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6201 by norm_num)]

theorem exercise43 : HasDerivAt (fun t : ℝ => t * Real.sqrt (80^2 + 30^2 - 2*80*30*Real.cos (π/4))) (Real.sqrt (7300 - 2400*Real.sqrt 2)) 1 := by
  apply ((hasDerivAt_id' (1:ℝ)).mul_const _).congr_deriv
  rw [Real.cos_pi_div_four,one_mul]
  congr 1
  ring

theorem exercise44 : radial 60 90 (-22) 0 = -1320/Real.sqrt 11700 := by
  norm_num [radial]

theorem exercise45 : radial 20 72 20 (-18) = -896/Real.sqrt 5584 := by
  norm_num [radial]

/-! ### 4.2 Tangent approximations, differentials and errors -/

def linear (f : ℝ → ℝ) (a x : ℝ) := f a + deriv f a * (x-a)
def differential (f : ℝ → ℝ) (x dx : ℝ) := deriv f x * dx

theorem linear_value {f : ℝ → ℝ} {a v : ℝ} (h : HasDerivAt f v a) (x : ℝ) :
    linear f a x = f a + v*(x-a) := by
  rw [linear,h.deriv]

theorem differential_value {f : ℝ → ℝ} {a v : ℝ} (h : HasDerivAt f v a) (dx : ℝ) :
    differential f a dx = v*dx := by
  rw [differential,h.deriv]

theorem example5 : linear Real.sqrt 9 9.1 = 181/60 := by
  have hs : Real.sqrt 9 = 3 := by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [linear_value (Real.hasDerivAt_sqrt (by norm_num : (9:ℝ) ≠ 0)),hs]
  norm_num

theorem checkpoint5 : linear (fun x : ℝ => x ^ (1/3:ℝ)) 8 8.1 = 2+1/120 := by
  have h : (8:ℝ) ^ (1/3:ℝ) = 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [linear_value (Real.hasDerivAt_rpow_const (x:=8) (p:=1/3) (Or.inl (by norm_num)))]
  rw [Real.rpow_sub_one (by norm_num : (8:ℝ) ≠ 0), h]
  norm_num

theorem example6 : linear Real.sin (π/3) (62*π/180) = Real.sqrt 3/2 + π/180 := by
  rw [linear_value (Real.hasDerivAt_sin _), Real.sin_pi_div_three, Real.cos_pi_div_three]
  ring

theorem checkpoint6 (x : ℝ) : linear Real.cos (π/2) x = π/2 - x := by
  rw [linear_value (Real.hasDerivAt_cos _), Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem example7 (n x : ℝ) : linear (fun t => (1+t)^n) 0 x = 1+n*x := by
  have h : HasDerivAt (fun t : ℝ => (1+t)^n) n 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const (p:=n) (Or.inl (by norm_num))).congr_deriv
    norm_num
  rw [linear_value h]
  norm_num

theorem example7Estimate : linear (fun t : ℝ => (1+t)^(3:ℝ)) 0 0.01 = 1.03 := by
  rw [example7]
  norm_num

theorem checkpoint7 (x : ℝ) : linear (fun t : ℝ => (1+t)^4) 0 x = 1+4*x := by
  erw [linear_value (((hasDerivAt_id' (0:ℝ)).const_add 1).pow 4)]
  norm_num [Pi.pow_apply]

theorem example8 (x dx : ℝ) :
    differential (fun t => t^2+2*t) x dx = (2*x+2)*dx ∧
    differential Real.cos x dx = -Real.sin x * dx := by
  erw [differential_value ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 2)),
    differential_value (Real.hasDerivAt_cos x)]
  norm_num

theorem example8Values : differential (fun t => t^2+2*t) 3 0.1 = 0.8 ∧
    differential Real.cos 3 0.1 = -Real.sin 3 / 10 := by
  rw [(example8 _ _).1,(example8 _ _).2]
  norm_num <;> ring

theorem checkpoint8 (x dx : ℝ) :
    differential (fun t => Real.exp (t^2)) x dx = 2*x*Real.exp (x^2)*dx := by
  rw [differential_value (hasDerivAt_pow 2 x).exp]
  ring

def change (f : ℝ → ℝ) (x h : ℝ) := f (x+h) - f x

theorem example9 : change (fun t => t^2+2*t) 3 0.1 = 0.81 ∧
    differential (fun t => t^2+2*t) 3 0.1 = 0.8 := by
  rw [(example8 _ _).1]
  norm_num [change]

theorem checkpoint9 : change (fun t => t^2+2*t) 3 0.2 = 1.64 ∧
    differential (fun t => t^2+2*t) 3 0.2 = 1.6 := by
  rw [(example8 _ _).1]
  norm_num [change]

theorem example10 : differential (fun t => t^3) 5 0.1 = 7.5 ∧
    ((5:ℝ)-0.1)^3 = 117.649 ∧ ((5:ℝ)+0.1)^3 = 132.651 := by
  rw [differential_value (hasDerivAt_pow 3 _)]
  norm_num

theorem checkpoint10 : differential (fun t => t^3) 6 0.2 = 21.6 := by
  rw [differential_value (hasDerivAt_pow 3 _)]
  norm_num

def ball (r : ℝ) := (4*π/3)*r^3

theorem ballDifferential (r dr : ℝ) : differential ball r dr = 4*π*r^2*dr := by
  unfold ball
  erw [differential_value ((hasDerivAt_pow 3 r).const_mul (4*π/3))]
  ring

theorem example11 : 100 * differential ball 4000 80 / ball 4000 = 6 := by
  rw [ballDifferential,ball]
  field_simp
  <;> ring

theorem checkpoint11 : 100 * differential ball 3950 100 / ball 3950 = 600/79 := by
  rw [ballDifferential,ball]
  field_simp
  <;> ring

theorem exercise46 (m b a x : ℝ) : linear (fun t => m*t+b) a x = m*x+b := by
  rw [linear_value (((hasDerivAt_id' a).const_mul m).add_const b)]
  ring

theorem exercise47 (f : ℝ → ℝ) (a : ℝ) :
    (∀ x, linear f a x = f a) ↔ deriv f a = 0 := by
  constructor
  · intro h
    specialize h (a+1)
    simpa [linear] using h
  · intro h x
    simp [linear,h]

/-- A more distant point may have smaller error. -/
theorem exercise48 : let f : ℝ → ℝ := fun t => t^2*(2-t);
    |f 2 - linear f 0 2| < |f 1 - linear f 0 1| := by
  dsimp only
  have h := (hasDerivAt_pow 2 (0:ℝ)).mul ((hasDerivAt_id' (0:ℝ)).const_sub 2)
  erw [linear_value h,linear_value h]
  norm_num [Pi.mul_apply]

theorem exercise49 (f : ℝ → ℝ) (a : ℝ) :
    (∀ x, linear f a x = f x) ↔ ∃ m b : ℝ, ∀ x, f x = m*x+b := by
  constructor
  · intro h
    refine ⟨deriv f a, f a - deriv f a * a, fun x => ?_⟩
    exact (h x).symm.trans (by unfold linear; ring)
  · rintro ⟨m,b,h⟩ x
    rw [show f = (fun t => m*t+b) from funext h]
    exact exercise46 m b a x

theorem exercise50 (x : ℝ) : linear (fun t => t+t^4) 0 x = x := by
  erw [linear_value ((hasDerivAt_id' (0:ℝ)).add (hasDerivAt_pow 4 0))]
  norm_num [Pi.add_apply]

theorem exercise51 (x : ℝ) : linear (fun t => 1/t) 2 x = 1-x/4 := by
  erw [linear_value ((hasDerivAt_const (2:ℝ) (1:ℝ)).div (hasDerivAt_id' 2) (by norm_num))]
  norm_num [Pi.div_apply] <;> ring

theorem exercise52 (x : ℝ) : linear Real.tan (π/4) x = 1+2*(x-π/4) := by
  have hc : Real.cos (π/4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  rw [linear_value (Real.hasDerivAt_tan hc),Real.tan_pi_div_four,Real.cos_pi_div_four,div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem exercise53 (x : ℝ) : linear Real.sin (π/2) x = 1 := by
  rw [linear_value (Real.hasDerivAt_sin _), Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

theorem exercise54 (x : ℝ) : linear (fun t => t*Real.sin t) (2*π) x = 2*π*(x-2*π) := by
  erw [linear_value ((hasDerivAt_id' (2*π)).mul (Real.hasDerivAt_sin _))]
  simp [Pi.mul_apply,Real.sin_two_pi,Real.cos_two_pi]

theorem exercise55 (x : ℝ) : linear (fun t => Real.sin t ^ 2) 0 x = 0 := by
  erw [linear_value ((Real.hasDerivAt_sin 0).pow 2)]
  norm_num [Pi.pow_apply]

theorem exercise56 : linear (fun t => t^6) 2 2.001 = 64.192 ∧ |(2.001:ℝ)^6-64.192| < 0.01 := by
  rw [linear_value (hasDerivAt_pow 6 _)]
  norm_num

theorem exercise57 : linear Real.sin 0 0.02 = 0.02 := by
  rw [linear_value (Real.hasDerivAt_sin 0)]
  norm_num

theorem exercise58 : linear Real.cos 0 0.03 = 1 := by
  rw [linear_value (Real.hasDerivAt_cos 0)]
  norm_num

theorem exercise59 : linear (fun t => Real.sqrt (Real.sqrt t)) 16 15.99 = 1.9996875 := by
  have h : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have k : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [linear_value ((Real.hasDerivAt_sqrt (by norm_num : (16:ℝ) ≠ 0)).sqrt (by positivity)),h,k]
  norm_num

theorem exercise60 : linear (fun t => 1/t) 1 0.98 = 1.02 ∧ |1/(0.98:ℝ)-1.02| < 0.01 := by
  erw [linear_value ((hasDerivAt_const (1:ℝ) (1:ℝ)).div (hasDerivAt_id' 1) (by norm_num))]
  norm_num [Pi.div_apply]

theorem exercise61 : linear Real.sin π 3.14 = π-3.14 := by
  rw [linear_value (Real.hasDerivAt_sin _), Real.sin_pi,Real.cos_pi]
  ring

theorem exercise62 : linear (fun t => t^3) 1 1.01 = 1.03 ∧ (1.01:ℝ)^3-1.03 = 0.000301 := by
  rw [linear_value (hasDerivAt_pow 3 _)]
  norm_num

theorem exercise63 : linear Real.cos 0 0.01 = 1 ∧ |Real.cos 0.01-1| = 1-Real.cos 0.01 := by
  rw [linear_value (Real.hasDerivAt_cos 0), abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  norm_num <;> ring

theorem exercise64 : linear (fun t => Real.sin t ^ 2) 0 0.01 = 0 ∧ |Real.sin 0.01 ^ 2 - 0| = Real.sin 0.01 ^ 2 := by
  exact ⟨exercise55 _, by rw [sub_zero, abs_of_nonneg (sq_nonneg (Real.sin 0.01))]⟩

theorem exercise65 : linear (fun t => 1/t^3) 1 1.01 = 0.97 ∧ 1/(1.01:ℝ)^3-0.97 = 60803/103030100 := by
  erw [linear_value ((hasDerivAt_const (1:ℝ) (1:ℝ)).div (hasDerivAt_pow 3 1) (by norm_num))]
  norm_num [Pi.div_apply]

theorem exercise66 : linear (fun t => t^10) 1 1.1 = 2 ∧ (1.1:ℝ)^10-2 = 0.5937424601 := by
  rw [linear_value (hasDerivAt_pow 10 _)]
  norm_num

theorem exercise67 : linear Real.sqrt 9 8.99 = 1799/600 ∧ (1799:ℝ)/600 - Real.sqrt 8.99 = (1/360000)/(1799/600+Real.sqrt 8.99) := by
  have h : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [linear_value (Real.hasDerivAt_sqrt (by norm_num : (9:ℝ) ≠ 0)),h]
  constructor
  · norm_num
  · apply (eq_div_iff (by positivity)).2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8.99)]

theorem exercise68 (x dx : ℝ)  :
    differential (fun t => 3*t^4+t^2-2*t+1) x dx = (12*x^3+2*x-2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => 3*t^4+t^2-2*t+1) (12*x^3+2*x-2) x := by
    apply (((((hasDerivAt_pow 4 x).const_mul 3).add (hasDerivAt_pow 2 x)).sub ((hasDerivAt_id' x).const_mul 2)).add_const 1).congr_deriv
    ring
  exact differential_value hd dx

theorem exercise69 (x dx : ℝ)  :
    differential (fun t => t*Real.cos t) x dx = (Real.cos x-x*Real.sin x)*dx := by
  have hd : HasDerivAt (fun t : ℝ => t*Real.cos t) (Real.cos x-x*Real.sin x) x := by
    apply ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).congr_deriv
    ring
  exact differential_value hd dx

theorem exercise70 (x dx : ℝ) (h : 1+x ≠ 0) :
    differential (fun t => Real.sqrt (1+t)) x dx = (1/(2*Real.sqrt (1+x)))*dx := by
  have hd : HasDerivAt (fun t : ℝ => Real.sqrt (1+t)) (1/(2*Real.sqrt (1+x))) x := by
    apply (((hasDerivAt_id' x).const_add 1).sqrt h).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise71 (x dx : ℝ) (h : x-1 ≠ 0) :
    differential (fun t => (t^2+2)/(t-1)) x dx = ((x^2-2*x-2)/(x-1)^2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => (t^2+2)/(t-1)) ((x^2-2*x-2)/(x-1)^2) x := by
    apply (((hasDerivAt_pow 2 x).add_const 2).div ((hasDerivAt_id' x).sub_const 1) h).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise72 (x dx : ℝ)  :
    differential (fun t => 3*t^2-t+6) x dx = (6*x-1)*dx := by
  have hd : HasDerivAt (fun t : ℝ => 3*t^2-t+6) (6*x-1) x := by
    apply ((((hasDerivAt_pow 2 x).const_mul 3).sub (hasDerivAt_id' x)).add_const 6).congr_deriv
    ring
  exact differential_value hd dx

theorem exercise72Value : differential (fun t => 3*t^2-t+6) (2) (0.1) = 1.1 := by
  rw [exercise72]
  norm_num <;> field_simp <;> ring

theorem exercise73 (x dx : ℝ) (h : x+1 ≠ 0) :
    differential (fun t => 1/(t+1)) x dx = (-1/(x+1)^2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => 1/(t+1)) (-1/(x+1)^2) x := by
    apply ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).add_const 1) h).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise73Value : differential (fun t => 1/(t+1)) (1) (0.25) = -1/16 := by
  rw [exercise73 _ _ (by norm_num)]
  norm_num <;> field_simp <;> ring

theorem exercise74 (x dx : ℝ) (h : Real.cos x ≠ 0) :
    differential (fun t => Real.tan t) x dx = (1/Real.cos x ^ 2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => Real.tan t) (1/Real.cos x ^ 2) x := by
    apply (Real.hasDerivAt_tan h).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise74Value : differential (fun t => Real.tan t) (0) (π/10) = π/10 := by
  rw [exercise74 _ _ (by norm_num)]
  norm_num <;> field_simp <;> ring

theorem exercise75 (x dx : ℝ) (h : 0 < x+1) :
    differential (fun t => (3*t^2+2)/Real.sqrt (t+1)) x dx = ((6*x*Real.sqrt (x+1)-(3*x^2+2)*(1/(2*Real.sqrt (x+1))))/Real.sqrt (x+1)^2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => (3*t^2+2)/Real.sqrt (t+1)) ((6*x*Real.sqrt (x+1)-(3*x^2+2)*(1/(2*Real.sqrt (x+1))))/Real.sqrt (x+1)^2) x := by
    apply ((((hasDerivAt_pow 2 x).const_mul 3).add_const 2).div (((hasDerivAt_id' x).add_const 1).sqrt h.ne') (by exact (Real.sqrt_pos.2 h).ne')).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise75Value : differential (fun t => (3*t^2+2)/Real.sqrt (t+1)) (0) (0.1) = -0.1 := by
  rw [exercise75 _ _ (by norm_num)]
  norm_num <;> field_simp <;> ring

theorem exercise76 (x dx : ℝ) (h : x ≠ 0) :
    differential (fun t => Real.sin (2*t)/t) x dx = ((2*Real.cos (2*x)*x-Real.sin (2*x))/x^2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (2*t)/t) ((2*Real.cos (2*x)*x-Real.sin (2*x))/x^2) x := by
    apply (((hasDerivAt_id' x).const_mul 2).sin.div (hasDerivAt_id' x) h).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise76Value : differential (fun t => Real.sin (2*t)/t) (π) (0.25) = 1/(2*π) := by
  rw [exercise76 _ _ (by exact Real.pi_ne_zero),Real.sin_two_pi,Real.cos_two_pi]
  norm_num <;> field_simp <;> ring

theorem exercise77 (x dx : ℝ) (h : x ≠ 0) :
    differential (fun t => t^3+2*t+1/t) x dx = (3*x^2+2-1/x^2)*dx := by
  have hd : HasDerivAt (fun t : ℝ => t^3+2*t+1/t) (3*x^2+2-1/x^2) x := by
    apply (((hasDerivAt_pow 3 x).add ((hasDerivAt_id' x).const_mul 2)).add ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h)).congr_deriv
    field_simp <;> ring
  exact differential_value hd dx

theorem exercise77Value : differential (fun t => t^3+2*t+1/t) (1) (0.05) = 0.2 := by
  rw [exercise77 _ _ (by norm_num)]
  norm_num <;> field_simp <;> ring

theorem exercise78 : differential (fun t => t^3) 10 (10.1-10) = 30 := by
  rw [differential_value (hasDerivAt_pow 3 _)]
  norm_num

theorem exercise79 (x dx : ℝ) : differential (fun t => 6*t^2) x dx = 12*x*dx := by
  rw [differential_value ((hasDerivAt_pow 2 _).const_mul 6)]
  ring

theorem exercise80 (r dr : ℝ) : differential (fun t => 4*π*t^2) r dr = 8*π*r*dr := by
  rw [differential_value ((hasDerivAt_pow 2 _).const_mul (4*π))]
  ring

theorem exercise81 (r dr : ℝ) : differential ball r dr = 4*π*r^2*dr := by
  exact ballDifferential r dr

theorem exercise82 : differential (fun h => π*2^2*h) 3 (3.05-3) = π/5 := by
  rw [differential_value ((hasDerivAt_id' _).const_mul (π*2^2))]
  ring

theorem exercise83 : differential (fun r => 3*π*r^2) 2 (1.9-2) = -6*π/5 := by
  rw [differential_value ((hasDerivAt_pow 2 _).const_mul (3*π))]
  ring

theorem exercise84 : differential ball 5 0.1 = 10*π ∧ differential ball 5 0.1 / ball 5 = 0.06 := by
  rw [ballDifferential,ball]
  constructor <;> field_simp <;> ring

theorem exercise85 : differential (fun h => 10*20*h) 6 (-0.5) = -100 ∧ (100:ℝ)/(10*20*6) = 1/12 := by
  rw [differential_value ((hasDerivAt_id' _).const_mul (10*20:ℝ))]
  norm_num

theorem exercise86 : differential (fun s => π/3*((1-s)^2*(4-s))) 0 0.1 = -0.3*π ∧ 0.3*π/(4*π/3) = 0.225 := by
  have h := (hasDerivAt_id' (0:ℝ))
  erw [differential_value ((((h.const_sub 1).pow 2).mul (h.const_sub 4)).const_mul (π/3))]
  constructor <;> norm_num [Pi.mul_apply] <;> field_simp <;> ring

theorem exercise87 (x : ℝ) : linear (fun t => Real.sqrt (1-t)) 0 x = 1-x/2 := by
  rw [linear_value (((hasDerivAt_id' (0:ℝ)).const_sub 1).sqrt (by norm_num))]
  norm_num <;> ring

theorem exercise88 (x : ℝ) : linear (fun t => 1/(1-t^2)) 0 x = 1 := by
  erw [linear_value ((hasDerivAt_const (0:ℝ) (1:ℝ)).div ((hasDerivAt_pow 2 0).const_sub 1) (by norm_num))]
  norm_num [Pi.div_apply]

theorem exercise89 (c x : ℝ) (h : 0 < c) : linear (fun t => Real.sqrt (c^2+t^2)) 0 x = c := by
  rw [linear_value (((hasDerivAt_pow 2 (0:ℝ)).const_add (c^2)).sqrt (by positivity))]
  simp [Real.sqrt_sq h.le]

/-! ### 4.3 Extrema and critical points -/

theorem law1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ContinuousOn f (Set.Icc a b)) :
    (∃ x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x) ∧
    (∃ y ∈ Set.Icc a b, IsMaxOn f (Set.Icc a b) y) := by
  have hn : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  exact ⟨isCompact_Icc.exists_isMinOn hn h, isCompact_Icc.exists_isMaxOn hn h⟩

theorem law2 {f : ℝ → ℝ} {x : ℝ} (h : IsLocalExtr f x) : deriv f x = 0 :=
  h.deriv_eq_zero

theorem law3 {f : ℝ → ℝ} {x a b : ℝ} (hx : x ∈ Set.Icc a b)
    (he : IsExtrOn f (Set.Icc a b) x) : x = a ∨ x = b ∨ deriv f x = 0 := by
  rcases hx.1.eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases hx.2.eq_or_lt with k|k
  · exact Or.inr (Or.inl k)
  exact Or.inr (Or.inr (law2 (he.isLocalExtr (Icc_mem_nhds h k))))

def cubicExample (x : ℝ) := x^3/3-5*x^2/2+4*x

theorem example12 (x : ℝ) :
    HasDerivAt cubicExample ((x-1)*(x-4)) x ∧
    (x ≤ 2 → cubicExample x ≤ cubicExample 1) ∧
    (2 ≤ x → cubicExample 4 ≤ cubicExample x) := by
  unfold cubicExample
  refine ⟨?_,?_,?_⟩
  · apply ((((hasDerivAt_pow 3 x).div_const 3).sub
      (((hasDerivAt_pow 2 x).const_mul 5).div_const 2)).add
      ((hasDerivAt_id' x).const_mul 4)).congr_deriv
    ring
  · intro h
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 11-2*x by linarith)]
  · intro h
    nlinarith [mul_nonneg (sq_nonneg (x-4)) (show 0 ≤ 2*x+1 by linarith)]

theorem example12b (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t^2-1)^3) (6*x*(x-1)^2*(x+1)^2) x ∧
    -1 ≤ (x^2-1)^3 := by
  constructor
  · apply (((hasDerivAt_pow 2 x).sub_const 1).pow 3).congr_deriv
    ring
  · nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ (x^2-1.5)^2+0.75 by positivity)]

theorem example12c (x : ℝ) :
    HasDerivAt (fun t : ℝ => 4*t/(1+t^2)) (4*(1-x)*(1+x)/(1+x^2)^2) x ∧
    -2 ≤ 4*x/(1+x^2) ∧ 4*x/(1+x^2) ≤ 2 := by
  have h : 0 < 1+x^2 := by positivity
  refine ⟨?_,(le_div_iff₀ h).2 ?_,(div_le_iff₀ h).2 ?_⟩
  · apply (((hasDerivAt_id' x).const_mul 4).div ((hasDerivAt_pow 2 x).const_add 1) h.ne').congr_deriv
    ring
  · nlinarith [sq_nonneg (x+1)]
  · nlinarith [sq_nonneg (x-1)]

theorem checkpoint12 (x : ℝ) :
    deriv (fun t : ℝ => t^3-t^2/2-2*t+1) x = 0 ↔ x = 1 ∨ x = -2/3 := by
  have hd : HasDerivAt (fun t : ℝ => t^3-t^2/2-2*t+1) ((x-1)*(3*x+2)) x := by
    apply ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_id' x).const_mul 2)).add_const 1).congr_deriv
    ring
  rw [hd.deriv,mul_eq_zero,sub_eq_zero]
  exact or_congr Iff.rfl ⟨by intro h; linarith, by intro h; linarith⟩

theorem example13 (x : ℝ) (h : 1 ≤ x) (k : x ≤ 3) :
    -2 ≤ -x^2+3*x-2 ∧ -x^2+3*x-2 ≤ 1/4 := by
  constructor <;> nlinarith [sq_nonneg (x-1.5)]

theorem example13b (x : ℝ) (h : 0 ≤ x) (k : x ≤ 2) :
    -2 ≤ x^2-3*x^(2/3:ℝ) ∧ x^2-3*x^(2/3:ℝ) ≤ 0 := by
  set u := x^(2/3:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hc : u^3 = x^2 := by
    unfold u
    rw [← Real.rpow_mul_natCast h]
    norm_num
  have hb : u^2 ≤ 3 := by
    by_contra! hh
    have hh' : 1.5 < u := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hh (show 0 < u by linarith)]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+2 by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left hb hu]

theorem checkpoint13 (x : ℝ) (h : 1 ≤ x) (k : x ≤ 4) :
    -1 ≤ x^2-4*x+3 ∧ x^2-4*x+3 ≤ 3 := by
  constructor <;> nlinarith [sq_nonneg (x-2)]

theorem exercise90 (a b c x : ℝ) (ha : a ≠ 0) :
    deriv (fun t : ℝ => a*t^2+b*t+c) x = 0 ↔ x = -b/(2*a) := by
  have hd : HasDerivAt (fun t : ℝ => a*t^2+b*t+c) (2*a*x+b) x := by
    apply ((((hasDerivAt_pow 2 x).const_mul a).add
      ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv
    ring
  rw [hd.deriv, eq_div_iff (mul_ne_zero (by norm_num) ha)]
  constructor <;> intro h <;> linarith

theorem exercise91 : IsMinOn (fun x : ℝ => x) (Set.Icc 0 1) 0 ∧
    deriv (fun x : ℝ => x) 0 ≠ 0 :=
  ⟨fun _ h => h.1, by rw [(hasDerivAt_id' (0:ℝ)).deriv]; norm_num⟩

theorem exercise92 (x : ℝ) (h : 0 < x) (k : x < 1) :
    ∃ y z : ℝ, y ∈ Set.Ioo (0:ℝ) 1 ∧ z ∈ Set.Ioo (0:ℝ) 1 ∧ y < x ∧ x < z := by
  exact ⟨x/2, (x+1)/2, by constructor <;> linarith, by constructor <;> linarith,
    by linarith, by linarith⟩

theorem exercise93 : (0:ℝ) ∉ {x : ℝ | x ≠ 0} ∧
    (∀ x : ℝ, x ≠ 0 → ∃ y : ℝ, y ≠ 0 ∧ y^2 < x^2) := by
  refine ⟨fun h => h rfl, fun x h => ⟨x/2, by positivity, ?_⟩⟩
  nlinarith [sq_pos_of_ne_zero h]

theorem vertex (a b c x : ℝ) (ha : a ≠ 0) :
    a*x^2+b*x+c = a*(x-(-b/(2*a)))^2+(c-b^2/(4*a)) := by
  field_simp
  <;> ring

theorem exercise94 (a b c x : ℝ) (ha : a < 0) :
    a*x^2+b*x+c ≤ c-b^2/(4*a) := by
  rw [vertex a b c x ha.ne]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _))

/-- If a cubic had a global maximum at x, symmetric displacements
would both be nonpositive. Stationarity eliminates the linear term. -/
theorem exercise95 (a b c d x : ℝ) (ha : a ≠ 0) :
    ¬ ∀ t : ℝ, a*t^3+b*t^2+c*t+d ≤ a*x^3+b*x^2+c*x+d := by
  intro h
  have hd : HasDerivAt (fun t : ℝ => a*t^3+b*t^2+c*t+d) (3*a*x^2+2*b*x+c) x := by
    apply (((((hasDerivAt_pow 3 x).const_mul a).add
      ((hasDerivAt_pow 2 x).const_mul b)).add ((hasDerivAt_id' x).const_mul c)).add_const d).congr_deriv
    ring
  have hm : IsLocalMax (fun t : ℝ => a*t^3+b*t^2+c*t+d) x := Eventually.of_forall h
  have hs := hd.deriv.symm.trans hm.deriv_eq_zero
  have aux (u : ℝ) (hu : 0 < a*u + (3*a*x+b)) (hn : u ≠ 0) : False := by
    linarith only [h (x+u), mul_pos (sq_pos_of_ne_zero hn) hu, congrArg (fun z => z*u) hs]
  let u := (1-(3*a*x+b))/a
  have eq : a*u = 1-(3*a*x+b) := by unfold u; field_simp
  by_cases he : u = 0
  · rw [he,mul_zero] at eq
    exact aux a (by nlinarith [sq_nonneg a]) ha
  · exact aux u (by linarith) he

def spikes (x : ℝ) := if x = 0 ∨ x = 1 ∨ x = 2 then 10 else x

theorem exercise96 :
    (∀ x : ℝ, x = 0 ∨ x = 1 ∨ x = 2 → IsLocalMax spikes x) ∧
    (∀ x : ℝ, ¬ IsLocalMin spikes x) := by
  constructor
  · intro x hx
    apply Eventually.mono (Iio_mem_nhds (show x < 10 by rcases hx with h|h|h <;> linarith))
    intro y hy
    change y < 10 at hy
    change spikes y ≤ spikes x
    rw [spikes,spikes,if_pos hx]
    split <;> linarith
  · intro x h
    obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp h
    let u := min (ε/2) (1/8)
    have hu : 0 < u := by unfold u; positivity
    have huv : u ≤ 1/8 := min_le_right _ _
    have hue : u ≤ ε/2 := min_le_left _ _
    have aux (v : ℝ) (hv : 0 < v) (hv' : v ≤ u) : spikes x ≤ spikes (x-v) := by
      apply hb
      rw [Metric.mem_ball, Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hv]
      linarith
    have h1 := aux u hu le_rfl
    have h2 := aux (u/2) (by positivity) (by linarith)
    have hs (v : ℝ) (hp : 0 < v) (hl : v ≤ u) (hv : spikes x ≤ spikes (x-v)) :
        x-v = 0 ∨ x-v = 1 ∨ x-v = 2 := by
      by_contra he
      unfold spikes at hv
      rw [if_neg he] at hv
      split at hv
      · rename_i h0
        rcases h0 with k|k|k <;> linarith
      · linarith
    rcases hs u hu le_rfl h1 with k|k|k <;>
      rcases hs (u/2) (by positivity) (by linarith) h2 with j|j|j <;> linarith

theorem exercise97 : IsMaxOn (fun x : ℝ => x^2) (Set.Icc (-1) 1) (-1) ∧
    IsMaxOn (fun x : ℝ => x^2) (Set.Icc (-1) 1) 1 := by
  constructor <;> intro x hx <;> obtain ⟨h,k⟩ := hx <;> dsimp <;> nlinarith

theorem exercise98 (x : ℝ) : ∃ y z : ℝ, y < x ∧ x < z :=
  ⟨x-1,x+1,by linarith, by linarith⟩

theorem exercise99 (a : ℝ) :
    (∃ x : ℝ, ∀ t : ℝ, Real.exp (a*t) ≤ Real.exp (a*x)) ↔ a = 0 := by
  constructor
  · rintro ⟨x,h⟩
    by_contra ha
    nlinarith [Real.exp_le_exp.mp (h (x+a)),sq_pos_of_ne_zero ha]
  · intro h
    exact ⟨0,fun t => by simp [h]⟩

/-- A graph reading is a sequence of turning points and endpoints.
The ordinates are rounded estimates from the printed grid. -/
def valley (l m r : ℚ) : Prop := m < l ∧ m < r
def peak (l m r : ℚ) : Prop := l < m ∧ r < m
def graphBounds (lo hi : ℚ) (ys : List ℚ) : Prop := ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi

/-- Approximate abscissas in increasing order −3.8, −3, −1, 2, 3. -/
theorem exercise100 : valley 60 (-42) 9 ∧
    peak (-42) 9 0 ∧
    valley 9 0 30 ∧
    graphBounds (-42) 60 [60,-42,9,0,30] := by
  norm_num [valley, peak, graphBounds]

/-- Approximate abscissas in increasing order −2.3, −2, −1, 1, 2, 3. -/
theorem exercise101 : valley 10 (-12) 5 ∧
    peak (-12) 5 2 ∧
    valley 5 2 7 ∧
    peak 2 7 (-20) ∧
    graphBounds (-20) 10 [10,-12,5,2,7,-20] := by
  norm_num [valley, peak, graphBounds]

/-- Approximate abscissas in increasing order −3, −2, −1, 1, 2, 3. -/
theorem exercise102 : peak (-1) 0.65 (-0.33) ∧
    valley 0.65 (-0.33) 0.31 ∧
    peak (-0.33) 0.31 (-0.65) ∧
    valley 0.31 (-0.65) 1 ∧
    graphBounds (-1) 1 [-1,0.65,-0.33,0.31,-0.65,1] := by
  norm_num [valley, peak, graphBounds]

/-- Approximate abscissas in increasing order −2.6, −2, −1, 0, 1, 2, 2.6. -/
theorem exercise103 : valley 1 (-1.2) 0.25 ∧
    peak (-1.2) 0.25 0.07 ∧
    valley 0.25 0.07 0.25 ∧
    peak 0.07 0.25 (-1.2) ∧
    valley 0.25 (-1.2) 1 ∧
    graphBounds (-1.2) 1 [1,-1.2,0.25,0.07,0.25,-1.2,1] := by
  norm_num [valley, peak, graphBounds]

def graph104 (x : ℝ) := min (|x+3|/5) |x-3|
def graph105 (x : ℝ) := |x-1| - |x-2|
def graph106 (x : ℝ) := |(x-2)^3+27| + (11/10)*min ((x-2)^3+64) 0 + ((x-2)^3+27)/10
def graph107 (x : ℝ) := max (1-|x-2|) (1-|x+3|/4)

theorem exercise104 : Continuous graph104 ∧ ∀ x : ℝ, -4 ≤ x → x ≤ 4 →
    graph104 (-3) ≤ graph104 x ∧ graph104 3 ≤ graph104 x ∧ graph104 x ≤ graph104 2 := by
  refine ⟨by unfold graph104; fun_prop, ?_⟩
  intro x h k
  norm_num [graph104,min_def,abs_eq_max_neg,max_def]
  split_ifs <;> constructor <;> first | linarith | (constructor <;> linarith)

theorem exercise105 : Continuous graph105 ∧ ∀ x : ℝ, graph105 1 ≤ graph105 x ∧ graph105 x ≤ graph105 2 := by
  refine ⟨by unfold graph105; fun_prop, ?_⟩
  intro x
  norm_num [graph105,abs_eq_max_neg,max_def]
  split_ifs <;> constructor <;> linarith

theorem exercise106 : Continuous graph106 ∧ (∀ x : ℝ, -4 ≤ x → x ≤ 4 →
    graph106 (-1) ≤ graph106 x ∧ graph106 x ≤ graph106 4) ∧
    (∀ x : ℝ, x ≤ -1 → graph106 x ≤ graph106 (-2)) := by
  refine ⟨by unfold graph106; fun_prop, ?_⟩
  constructor
  · intro x hx0 hx
    have hl : -216 ≤ (x-2)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ x+4 by linarith) (show 0 ≤ (x-5)^2+27 by positivity)]
    have hu : (x-2)^3 ≤ 8 := by
      nlinarith [mul_nonneg (show 0 ≤ 4-x by linarith) (show 0 ≤ (x-1)^2+3 by positivity)]
    norm_num [graph106,min_def,abs_eq_max_neg,max_def]
    split_ifs <;> constructor <;> linarith
  · intro x hx
    have hu : (x-2)^3 ≤ -27 := by
      nlinarith [mul_nonneg (show 0 ≤ -1-x by linarith) (show 0 ≤ (x-3.5)^2+6.75 by positivity)]
    norm_num [graph106,min_def,abs_eq_max_neg,max_def]
    split_ifs <;> linarith

theorem exercise106Stationary : HasDerivAt graph106 0 2 := by
  have hd : HasDerivAt (fun x : ℝ => ((x-2)^3+27)*(11/10)) 0 2 := by
    apply (((((hasDerivAt_id' (2:ℝ)).sub_const 2).pow 3).add_const 27).mul_const (11/10)).congr_deriv
    norm_num
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (1:ℝ) < 2 by norm_num)] with x hx
  change 1 < x at hx
  have hp : 0 ≤ (x-2)^3+27 := by
    nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (show 0 ≤ (x-3.5)^2+6.75 by positivity)]
  rw [graph106,abs_of_nonneg hp,min_eq_right (by linarith)]
  ring

theorem exercise107 : Continuous graph107 ∧ ∀ x : ℝ, -4 ≤ x → x ≤ 4 →
    graph107 4 ≤ graph107 x ∧ graph107 x ≤ graph107 2 ∧ graph107 x ≤ graph107 (-3) ∧
    (0 ≤ x → x ≤ 2 → graph107 1 ≤ graph107 x) := by
  refine ⟨by unfold graph107; fun_prop, ?_⟩
  intro x hx hy
  norm_num [graph107,abs_eq_max_neg,max_def]
  split_ifs
  all_goals repeat' apply And.intro
  all_goals intros <;> linarith

theorem exercise108 (x : ℝ)  :
    HasDerivAt (fun t : ℝ => 4*t^3-3*t) (3*(2*x-1)*(2*x+1)) x ∧
    ((3*(2*x-1)*(2*x+1)) = 0 ↔ x = 1/2 ∨ x = -1/2) := by
  constructor
  · apply (((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_id' x).const_mul 3)).congr_deriv
    ring
  · rw [mul_eq_zero,mul_eq_zero]
    constructor
    · rintro ((h|h)|h) <;> first | left; linarith | right; linarith
    · rintro (h|h) <;> rw [h] <;> norm_num

theorem exercise109 (x : ℝ) (h : 0 < x) :
    HasDerivAt (fun t : ℝ => 4*Real.sqrt t - t^2) (2/Real.sqrt x - 2*x) x ∧
    ((2/Real.sqrt x - 2*x) = 0 ↔ x = 1) := by
  constructor
  · apply (((Real.hasDerivAt_sqrt h.ne').const_mul 4).sub (hasDerivAt_pow 2 x)).congr_deriv
    field_simp <;> ring
  · constructor
    · intro e
      have he : 2 = 2*x*Real.sqrt x := (div_eq_iff (Real.sqrt_pos.mpr h).ne').1 (sub_eq_zero.mp e)
      have hc := congrArg (fun z : ℝ => z^2) he
      rw [mul_pow,Real.sq_sqrt h.le] at hc
      have hh : (x-1)*(x^2+x+1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by positivity))
    · intro e; rw [e]; norm_num

theorem exercise110 (x : ℝ) (h : x-1 ≠ 0) :
    HasDerivAt (fun t : ℝ => 1/(t-1)) (-1/(x-1)^2) x ∧
    ((-1/(x-1)^2) = 0 ↔ False) := by
  constructor
  · apply ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).sub_const 1) h).congr_deriv
    field_simp <;> ring
  · exact iff_false_intro (div_ne_zero (by norm_num) (pow_ne_zero _ h))

theorem exercise111 (x : ℝ) (h : 0 < x-2) :
    HasDerivAt (fun t : ℝ => Real.log (t-2)) (1/(x-2)) x ∧
    ((1/(x-2)) = 0 ↔ False) := by
  constructor
  · apply (((hasDerivAt_id' x).sub_const 2).log h.ne').congr_deriv
    ring
  · exact iff_false_intro (by positivity)

theorem exercise112 (x : ℝ) (h : Real.cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.tan t) (1/Real.cos x ^ 2) x ∧
    ((1/Real.cos x ^ 2) = 0 ↔ False) := by
  constructor
  · apply (Real.hasDerivAt_tan h).congr_deriv
    ring
  · exact iff_false_intro (by positivity)

theorem exercise113 (x : ℝ) (h : 0 < 4-x^2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (4-t^2)) (-x/Real.sqrt (4-x^2)) x ∧
    ((-x/Real.sqrt (4-x^2)) = 0 ↔ x = 0) := by
  constructor
  · apply (((hasDerivAt_pow 2 x).const_sub 4).sqrt h.ne').congr_deriv
    field_simp <;> ring
  · rw [div_eq_zero_iff,neg_eq_zero]
    simp [(Real.sqrt_pos.mpr h).ne']

theorem exercise114 (x : ℝ) (h : 0 < x) :
    HasDerivAt (fun t : ℝ => t*Real.sqrt t-3*t^2*Real.sqrt t) (3*Real.sqrt x*(1-5*x)/2) x ∧
    ((3*Real.sqrt x*(1-5*x)/2) = 0 ↔ x = 1/5) := by
  constructor
  · apply (((hasDerivAt_id' x).mul (Real.hasDerivAt_sqrt h.ne')).sub (((hasDerivAt_pow 2 x).const_mul 3).mul (Real.hasDerivAt_sqrt h.ne'))).congr_deriv
    have hp := Real.sqrt_pos.mpr h
    field_simp
    <;> rw [Real.sq_sqrt h.le] <;> ring
  · have hp : 3*Real.sqrt x ≠ 0 := by positivity
    rw [div_eq_zero_iff,mul_eq_zero]
    simp [hp] <;> constructor <;> intro k <;> linarith

theorem exercise115 (x : ℝ) (h : x^2+2*x-3 ≠ 0) :
    HasDerivAt (fun t : ℝ => (t^2-1)/(t^2+2*t-3)) (2*(x-1)^2/(x^2+2*x-3)^2) x ∧
    ((2*(x-1)^2/(x^2+2*x-3)^2) = 0 ↔ False) := by
  constructor
  · apply (((hasDerivAt_pow 2 x).sub_const 1).div (((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 2)).sub_const 3) h).congr_deriv
    simp only [Pi.add_apply] <;> ring
  · have hx : x-1 ≠ 0 := by intro he; apply h; rw [sub_eq_zero.mp he]; norm_num
    exact iff_false_intro (by positivity)

theorem exercise116 (x : ℝ)  :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2*Real.sin x*Real.cos x) x ∧
    ((2*Real.sin x*Real.cos x) = 0 ↔ Real.sin x = 0 ∨ Real.cos x = 0) := by
  constructor
  · apply ((Real.hasDerivAt_sin x).pow 2).congr_deriv
    ring
  · simp [mul_eq_zero]

theorem exercise117 (x : ℝ) (h : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t + 1/t) ((x-1)*(x+1)/x^2) x ∧
    (((x-1)*(x+1)/x^2) = 0 ↔ x = 1 ∨ x = -1) := by
  constructor
  · apply ((hasDerivAt_id' x).add ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h)).congr_deriv
    field_simp <;> ring
  · rw [div_eq_zero_iff,mul_eq_zero,sub_eq_zero]
    simp [h,add_eq_zero_iff_eq_neg]

theorem exercise118 (x : ℝ) (h : -1 ≤ x) (k : x ≤ 4) : x^2+3 ≤ 4^2+3 := by
  nlinarith

theorem exercise119 (x : ℝ) (h : 1 ≤ x) (k : x ≤ 4) : x^2+2*x ≤ 4^2+2*4 := by
  nlinarith

theorem exercise120 (x : ℝ) (h : -1 ≤ x) (k : x ≤ 1) : (x-x^2)^2 ≤ 4 ∧ (0 ≤ x → (x-x^2)^2 ≤ 1/16) := by
  have hu : x-x^2 ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  have hl : -2 ≤ x-x^2 := by nlinarith
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 2-(x-x^2) by linarith) (show 0 ≤ x-x^2+2 by linarith)]
  · intro hp
    have hh : 0 ≤ x-x^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hh]

theorem exercise121 (x : ℝ) (h : 0 < x) (k : x < 1) : ∃ y : ℝ, 0 < y ∧ y < 1 ∧ 1/(x-x^2) < 1/(y-y^2) := by
  have hp : 0 < x-x^2 := by nlinarith
  let y := (x-x^2)/2
  have hy : 0 < y := by unfold y; positivity
  have hk : y < 1 := by unfold y; nlinarith
  refine ⟨y,hy,hk,one_div_lt_one_div_of_lt (by nlinarith) ?_⟩
  have hh : 2*y = x-x^2 := by unfold y; ring
  nlinarith

theorem exercise122 (x : ℝ) (h : 1 ≤ x) : Real.sqrt (9-x) ≤ Real.sqrt (9-1) := by
  exact Real.sqrt_le_sqrt (by linarith)

theorem exercise123 (x : ℝ) (h : x ≤ 2*π) : x+Real.sin x ≤ 2*π := by
  have hp := Real.abs_sin_le_abs (x:=2*π-x)
  rw [Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi,abs_of_nonneg (sub_nonneg.mpr h)] at hp
  linarith [(abs_le.mp hp).1]

theorem exercise124 (x : ℝ) (h : 0 ≤ x) (k : x ≤ 100) : x/(1+x) ≤ 100/101 := by
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem exercise125 (x : ℝ) (h : -3 ≤ x) (k : x ≤ 2) : |x+1|+|x-1| ≤ 6 := by
  rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
  split_ifs <;> linarith

theorem exercise126 (x : ℝ) (h : 0 ≤ x) : Real.sqrt x - Real.sqrt (x^3) ≤ 2*Real.sqrt 3/9 := by
  rw [show Real.sqrt (x^3) = Real.sqrt x ^ 3 by
    rw [show x^3 = x^2*x by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h]
    calc
      x * Real.sqrt x = Real.sqrt x ^ 2 * Real.sqrt x := by rw [Real.sq_sqrt h]
      _ = _ := by ring]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := mul_nonneg (sq_nonneg (Real.sqrt x - Real.sqrt 3/3)) (show 0 ≤ Real.sqrt x + 2*Real.sqrt 3/3 by positivity)
  nlinarith [congrArg (fun z => z * Real.sqrt x) hs,congrArg (fun z => z * Real.sqrt 3) hs]

theorem exercise127 (x : ℝ) : Real.sin x + Real.cos x ≤ Real.sqrt 2 ∧ Real.sin (π/4)+Real.cos (π/4) = Real.sqrt 2 := by
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.sin x - Real.cos x),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  · rw [Real.sin_pi_div_four,Real.cos_pi_div_four]; ring

theorem exercise128 (x : ℝ) : 4*Real.sin x - 3*Real.cos x ≤ 5 ∧ (4*Real.sin x - 3*Real.cos x = 5 ↔ Real.sin x = 4/5 ∧ Real.cos x = -3/5) := by
  have hs := Real.sin_sq_add_cos_sq x
  have h1 := sq_nonneg (Real.sin x-4/5)
  have h2 := sq_nonneg (Real.cos x+3/5)
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro h
    have hu : (Real.sin x-4/5)^2 = 0 := by nlinarith
    have hv : Real.sin x-4/5 = 0 := by nlinarith
    constructor <;> linarith
  · rintro ⟨h,k⟩; linarith

theorem exercise129 (x : ℝ) : 1 ≤ x^2+4*x+5 ∧ (x^2+4*x+5 = 1 ↔ x = -2) := by
  refine ⟨by nlinarith [sq_nonneg (x+2)], ?_⟩
  rw [show x^2+4*x+5 = (x+2)^2+1 by ring]
  simp [add_eq_zero_iff_eq_neg]

theorem exercise130 (x : ℝ) : (x ≤ 4 → x^3-12*x ≤ 16) ∧ (-4 ≤ x → -16 ≤ x^3-12*x) := by
  constructor
  · intro h; nlinarith [mul_nonneg (sq_nonneg (x+2)) (sub_nonneg.mpr h)]
  · intro h; nlinarith [mul_nonneg (sq_nonneg (x-2)) (show 0 ≤ x+4 by linarith)]

theorem exercise131 (x : ℝ) : -135 ≤ 3*x^4+8*x^3-18*x^2 ∧ (0 ≤ x → -7 ≤ 3*x^4+8*x^3-18*x^2) ∧ (-1 ≤ x → x ≤ 1 → 3*x^4+8*x^3-18*x^2 ≤ 0) := by
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_nonneg (sq_nonneg (x+3)) (show 0 ≤ 3*x^2-10*x+15 by nlinarith [sq_nonneg (3*x-5)])]
  · intro h; nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 3*x^2+14*x+7 by positivity)]
  · intro h k; nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 18-3*x^2-8*x by nlinarith)]

theorem exercise132 (x : ℝ) (h : 0 ≤ x) (k : x ≤ 1) : 0 ≤ x^3*(1-x)^6 ∧ x^3*(1-x)^6 ≤ (4/27)^3 := by
  have hp : x*(1-x)^2 ≤ 4/27 := by nlinarith [mul_nonneg (sq_nonneg (x-1/3)) (show 0 ≤ 4/3-x by linarith)]
  refine ⟨by positivity, ?_⟩
  rw [show x^3*(1-x)^6 = (x*(1-x)^2)^3 by ring]
  exact pow_le_pow_left₀ (by positivity) hp 3

theorem exercise133 (x : ℝ) : (1 < x → 3+4*Real.sqrt 2 ≤ (x^2+x+6)/(x-1)) ∧ (x < 1 → (x^2+x+6)/(x-1) ≤ 3-4*Real.sqrt 2) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · intro h; apply (le_div_iff₀ (by linarith)).2; nlinarith [sq_nonneg (x-1-2*Real.sqrt 2)]
  · intro h; apply (div_le_iff_of_neg (by linarith)).2; nlinarith [sq_nonneg (x-1+2*Real.sqrt 2)]

theorem exercise134 (x : ℝ) (h : x ≠ 1) : (x^2-1)/(x-1) = x+1 := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).2
  ring

theorem exercise135 (x : ℝ) (h : x^2 ≤ 1) : |3*x*Real.sqrt (1-x^2)| ≤ 3/2 := by
  have hs : (3*x*Real.sqrt (1-x^2))^2 ≤ (3/2:ℝ)^2 := by rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr h)]; nlinarith [sq_nonneg (x^2-1/2)]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem exercise136 (x : ℝ) : ∃ y z : ℝ, y+Real.sin y < x+Real.sin x ∧ x+Real.sin x < z+Real.sin z := by
  refine ⟨x-3,x+3,?_,?_⟩
  · linarith [Real.sin_le_one (x-3),Real.neg_one_le_sin x]
  · linarith [Real.neg_one_le_sin (x+3),Real.sin_le_one x]

theorem exercise137 (x : ℝ) : HasDerivAt (fun t : ℝ => 12*t^5+45*t^4+20*t^3-90*t^2-120*t+3) (60*(x+2)*(x+1)^2*(x-1)) x := by
  apply (((((((hasDerivAt_pow 5 x).const_mul 12).add ((hasDerivAt_pow 4 x).const_mul 45)).add ((hasDerivAt_pow 3 x).const_mul 20)).sub ((hasDerivAt_pow 2 x).const_mul 90)).sub ((hasDerivAt_id' x).const_mul 120)).add_const 3).congr_deriv
  ring

theorem exercise138 (x : ℝ) (h : x ≠ 2) : (x^3+6*x^2-x-30)/(x-2) = (x+4)^2-1 ∧ -1 ≤ (x^3+6*x^2-x-30)/(x-2) := by
  have e : (x^3+6*x^2-x-30)/(x-2) = (x+4)^2-1 := by apply (div_eq_iff (sub_ne_zero.mpr h)).2; ring
  exact ⟨e,by rw [e]; nlinarith [sq_nonneg (x+4)]⟩

theorem exercise139 (x : ℝ) : 0 ≤ Real.sqrt (4-x^2)/Real.sqrt (4+x^2) ∧ Real.sqrt (4-x^2)/Real.sqrt (4+x^2) ≤ 1 := by
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  rw [one_mul]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem exercise140 (x : ℝ) : x^2-1200*x+36400 = (x-600)^2-323600 ∧ -323600 ≤ x^2-1200*x+36400 := by
  exact ⟨by ring,by nlinarith [sq_nonneg (x-600)]⟩

theorem exercise141 (t : ℝ) : -4.9*t^2+60*t+5 ≤ 9245/49 ∧ -4.9*(300/49:ℝ)^2+60*(300/49)+5 = 9245/49 := by
  constructor
  · nlinarith [sq_nonneg (49*t-300)]
  · norm_num

theorem exercise142 (t : ℝ) : 25*t/(t^2+16) ≤ 25/8 ∧ (25*t/(t^2+16) = 25/8 ↔ t = 4) := by
  have hp : 0 < t^2+16 := by positivity
  refine ⟨(div_le_iff₀ hp).2 (by nlinarith [sq_nonneg (t-4)]), ?_⟩
  rw [div_eq_iff hp.ne']
  constructor
  · intro h
    have hs : (t-4)^2 = 0 := by linarith
    nlinarith
  · intro h; rw [h]; norm_num

theorem exercise143 (t : ℝ) (h : 0 ≤ t) : 0 ≤ 25*t/(t^2+16) ∧ (25*t/(t^2+16) = 0 ↔ t = 0) ∧ (4 ≤ t → t ≤ 40 → 125/202 ≤ 25*t/(t^2+16)) := by
  refine ⟨by positivity,?_,?_⟩
  · have hp : t^2+16 ≠ 0 := by positivity
    simp [div_eq_zero_iff,hp]
  · intro h1 h2
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ t-0.4 by linarith) (sub_nonneg.mpr h2)]

theorem exercise144 (x : ℝ) (h : 0 ≤ x) (k : x ≤ 2) : let f : ℝ → ℝ := fun t => if t ≤ 1 then t^2-4*t else t^2-4;
    f 1 ≤ f x ∧ f x ≤ f 0 ∧ f x ≤ f 2 := by
  dsimp only
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem exercise145 (x : ℝ) : let f : ℝ → ℝ := fun t => if t ≤ 1 then t^2+1 else t^2-4*t+5;
    f 0 ≤ f x ∧ f 2 ≤ f x ∧ (0 ≤ x → x ≤ 2 → f x ≤ f 1) := by
  dsimp only
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> intros <;> nlinarith [sq_nonneg (x-2)]

theorem exercise146 (a b c x : ℝ) (ha : 0 < a) : (deriv (fun t : ℝ => a*t^2+b*t+c) x = 0 ↔ x = -b/(2*a)) ∧ c-b^2/(4*a) ≤ a*x^2+b*x+c := by
  refine ⟨exercise90 a b c x ha.ne', ?_⟩
  rw [vertex a b c x ha.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem exercise147 (a x : ℝ) (ha : 1 < a) (hx : 1 ≤ x) : HasDerivAt (fun t : ℝ => (t-1)^a) (a*(x-1)^(a-1)) x ∧ (a*(x-1)^(a-1) = 0 ↔ x = 1) ∧ 0 ≤ (x-1)^a := by
  refine ⟨?_,?_,Real.rpow_nonneg (sub_nonneg.mpr hx) _⟩
  · apply (((hasDerivAt_id' x).sub_const 1).rpow_const (p:=a) (Or.inr ha.le)).congr_deriv
    ring
  · constructor
    · intro h; by_contra he
      have hp : 0 < x-1 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm he))
      have hq : 0 < a := by linarith
      exact (show 0 < a*(x-1)^(a-1) by positivity).ne' h
    · intro h; rw [h,sub_self,Real.zero_rpow (by linarith),mul_zero]

theorem exercise126Lower (x : ℝ) (h : 0 ≤ x) (k : x ≤ 4) :
    -6 ≤ Real.sqrt x - Real.sqrt (x^3) := by
  have b : Real.sqrt x ≤ 2 := by
    nlinarith [Real.sq_sqrt h]
  rw [show x^3 = x^2*x by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h]
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (Real.sqrt_nonneg x)]

theorem exercise126Attainment :
    Real.sqrt 4 - Real.sqrt (4^3) = -6 ∧
    Real.sqrt (1/3) - Real.sqrt ((1/3)^3) = 2*Real.sqrt 3/9 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num),
      show Real.sqrt (4^3) = 8 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num),
      show Real.sqrt (1/3) = Real.sqrt 3/3 by
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2 (by nlinarith),
      show Real.sqrt ((1/3)^3) = Real.sqrt 3/9 by
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2 (by nlinarith)]
  constructor <;> ring

theorem exercise127Lower (x : ℝ) :
    -Real.sqrt 2 ≤ Real.sin x + Real.cos x ∧
    Real.sin (5*π/4) + Real.cos (5*π/4) = -Real.sqrt 2 := by
  have h := (exercise127 (x+π)).1
  rw [Real.sin_add_pi, Real.cos_add_pi] at h
  refine ⟨by linarith, ?_⟩
  rw [show 5*π/4 = π/4+π by ring, Real.sin_add_pi, Real.cos_add_pi]
  linarith [(exercise127 x).2]

theorem exercise128Lower (x : ℝ) :
    -5 ≤ 4*Real.sin x - 3*Real.cos x ∧
    (4*Real.sin x - 3*Real.cos x = -5 ↔ Real.sin x = -4/5 ∧ Real.cos x = 3/5) := by
  obtain ⟨h,k⟩ := exercise128 (x+π)
  rw [Real.sin_add_pi, Real.cos_add_pi] at h k
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    obtain ⟨a,b⟩ := k.mp (by linarith)
    constructor <;> linarith
  · rintro ⟨a,b⟩
    linarith

theorem exercise130Extrema :
    IsLocalMax (fun x : ℝ => x^3-12*x) (-2) ∧ IsLocalMin (fun x : ℝ => x^3-12*x) 2 := by
  constructor
  · filter_upwards [Iio_mem_nhds (show (-2:ℝ) < 4 by norm_num)] with x hx
    exact ((exercise130 x).1 (le_of_lt hx)).trans (by norm_num)
  · filter_upwards [Ioi_mem_nhds (show (-4:ℝ) < 2 by norm_num)] with x hx
    exact le_trans (by norm_num) ((exercise130 x).2 (le_of_lt hx))

theorem exercise131Extrema :
    IsLocalMin (fun x : ℝ => 3*x^4+8*x^3-18*x^2) (-3) ∧
    IsLocalMin (fun x : ℝ => 3*x^4+8*x^3-18*x^2) 1 ∧
    IsLocalMax (fun x : ℝ => 3*x^4+8*x^3-18*x^2) 0 := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards with x
    exact le_trans (by norm_num) (exercise131 x).1
  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    exact le_trans (by norm_num) ((exercise131 x).2.1 (le_of_lt hx))
  · filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with x hx
    exact ((exercise131 x).2.2 hx.1.le hx.2.le).trans (by norm_num)

theorem exercise132Extrema :
    IsLocalMax (fun x : ℝ => x^3*(1-x)^6) (1/3) ∧
    IsLocalMin (fun x : ℝ => x^3*(1-x)^6) 1 := by
  constructor
  · filter_upwards [Ioo_mem_nhds (show (0:ℝ) < 1/3 by norm_num) (show (1:ℝ)/3 < 1 by norm_num)] with x hx
    exact (exercise132 x hx.1.le hx.2.le).2.trans (by norm_num)
  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    have h : 0 < x := hx
    change (1:ℝ)^3*(1-1)^6 ≤ x^3*(1-x)^6
    norm_num
    positivity

theorem exercise133Attainment (u : ℝ) (h : u^2 = 8) :
    ((1+u)^2+(1+u)+6)/((1+u)-1) = 3+2*u := by
  apply (div_eq_iff (by
    intro k
    have hu : u = 0 := by linarith
    rw [hu] at h
    norm_num at h)).2
  nlinarith

def polynomial137 (x : ℝ) : ℝ := 12*x^5+45*x^4+20*x^3-90*x^2-120*x+3

theorem exercise137Extrema :
    IsLocalMax polynomial137 (-2) ∧ IsLocalMin polynomial137 1 ∧
    polynomial137 (-2) = 59 ∧ polynomial137 1 = -130 := by
  refine ⟨?_,?_,by norm_num [polynomial137],by norm_num [polynomial137]⟩
  · filter_upwards [Iio_mem_nhds (show (-2:ℝ) < -3/2 by norm_num)] with x hx
    have hu : x + 2 ≤ 1/2 := by change x < -3/2 at hx; linarith
    have h : 0 ≤ 90-140*(x+2)+(75-12*(x+2))*(x+2)^2 :=
      add_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    change polynomial137 x ≤ polynomial137 (-2)
    unfold polynomial137
    nlinarith only [mul_nonneg (sq_nonneg (x+2)) h]
  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    have hu : 0 < x := hx
    have h : 0 ≤ 360+320*(x-1)+(105+12*(x-1))*(x-1)^2 :=
      add_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    change polynomial137 1 ≤ polynomial137 x
    unfold polynomial137
    nlinarith only [mul_nonneg (sq_nonneg (x-1)) h]

end PhysicsDegree.Applications.Rates
end
