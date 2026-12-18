import Limits.FunctionLimit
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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Derivatives.Definition

/-! ## §§3.1–3.2. The derivative at a point and as a function
Chapter PDF pp. 2–34. The two difference quotient characterizations below
allow each derivative certificate to be read as a punctured limit. The
physical rates use the units of the corresponding problems. Explicit formulas
chosen to interpolate pictured graphs are labeled as models.
-/

def secant (f : ℝ → ℝ) (a x : ℝ) := (f x-f a)/(x-a)

def difference (f : ℝ → ℝ) (a h : ℝ) := (f (a+h)-f a)/h

theorem secantShift (f : ℝ → ℝ) (a h : ℝ) :
    secant f a (a+h) = difference f a h := by
  simp [secant,difference]

theorem secantLimit (f : ℝ → ℝ) (a m : ℝ) :
    HasDerivAt f m a ↔ Tendsto (secant f a) (𝓝[≠] a) (𝓝 m) := by
  have he : slope f a = secant f a := by
    funext x
    exact slope_def_field f a x
  rw [hasDerivAt_iff_tendsto_slope,he]

theorem differenceLimit (f : ℝ → ℝ) (a m : ℝ) :
    HasDerivAt f m a ↔ Tendsto (difference f a) (𝓝[≠] 0) (𝓝 m) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have he : (fun h : ℝ => h⁻¹ • (f (a+h)-f a)) = difference f a := by
    funext h
    simp [difference,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he]

theorem law1 {f : ℝ → ℝ} {a : ℝ} (h : DifferentiableAt ℝ f a) :
    ContinuousAt f a := h.continuousAt

theorem rateUnique {f : ℝ → ℝ} {a m n : ℝ}
    (h : Tendsto (difference f a) (𝓝[≠] 0) (𝓝 m))
    (g : Tendsto (secant f a) (𝓝[≠] a) (𝓝 n)) : m=n :=
  ((differenceLimit _ _ _).mpr h).unique ((secantLimit _ _ _).mpr g)

def Tangent (f : ℝ → ℝ) (a m b : ℝ) : Prop :=
  Tendsto (difference f a) (𝓝[≠] 0) (𝓝 m) ∧
  ∀ x, f a + m*(x-a) = m*x+b

theorem tangentOf {f : ℝ → ℝ} {a m b : ℝ} (h : HasDerivAt f m a)
    (hb : f a=m*a+b) : Tangent f a m b := by
  refine ⟨(differenceLimit _ _ _).mp h, ?_⟩
  intro x
  rw [hb]
  ring

theorem lineRate (m b x : ℝ) : HasDerivAt (fun t => m*t+b) m x := by
  exact (((hasDerivAt_id' x).const_mul m).add_const b).congr_deriv (by ring)

theorem quadraticRate (a b c x : ℝ) :
    HasDerivAt (fun t => a*t^2+b*t+c) (2*a*x+b) x := by
  exact ((((hasDerivAt_pow 2 x).const_mul a).add
    ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by norm_num <;> ring)

theorem sqrtFour : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem sqrtNine : Real.sqrt 9 = 3 := by
  rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]

theorem sqrtSixteen : Real.sqrt 16 = 4 := by
  rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]

theorem reciprocalRate {u : ℝ → ℝ} {d x : ℝ} (c : ℝ)
    (h : HasDerivAt u d x) (hu : u x ≠ 0) :
    HasDerivAt (fun t => c/u t) (-c*d/(u x)^2) x := by
  exact ((hasDerivAt_const x c).div h hu).congr_deriv (by ring)

theorem example1 : Tangent (fun x => x^2) 3 6 (-9) :=
  tangentOf ((hasDerivAt_pow 2 (3:ℝ)).congr_deriv (by norm_num)) (by norm_num)

theorem example2 : Tendsto (difference (fun x => x^2) 3) (𝓝[≠] 0) (𝓝 6) :=
  example1.1

theorem example3 : Tangent (fun x => 1/x) 2 (-1/4) 1 :=
  tangentOf ((reciprocalRate 1 (hasDerivAt_id' (2:ℝ)) (by norm_num)).congr_deriv
    (by norm_num)) (by norm_num)

theorem checkpoint1 : HasDerivAt Real.sqrt (1/4) 4 :=
  (Real.hasDerivAt_sqrt (by norm_num : (4:ℝ) ≠ 0)).congr_deriv (by rw [sqrtFour]; norm_num)

theorem example4 :
    ([2.9,2.99,2.999,3.001,3.01,3.1] : List ℝ).map (secant (fun x => x^2) 3) =
      [5.9,5.99,5.999,6.001,6.01,6.1] ∧
    Tendsto (secant (fun x => x^2) 3) (𝓝[≠] 3) (𝓝 6) :=
  ⟨by norm_num [secant],(secantLimit _ _ _).mp ((differenceLimit _ _ _).mpr example2)⟩

theorem checkpoint2 :
    ([-0.1,-0.01,-0.001,0.001,0.01,0.1] : List ℝ).map (difference (fun x => x^2) 3) =
      [5.9,5.99,5.999,6.001,6.01,6.1] := by norm_num [difference]

theorem example5 :
    Tendsto (secant (fun x => 3*x^2-4*x+1) 2) (𝓝[≠] 2) (𝓝 8) := by
  apply (secantLimit _ _ _).mp
  exact ((((hasDerivAt_pow 2 (2:ℝ)).const_mul 3).sub
    ((hasDerivAt_id' (2:ℝ)).const_mul 4)).add_const 1).congr_deriv (by norm_num)

theorem example6 :
    Tendsto (difference (fun x => 3*x^2-4*x+1) 2) (𝓝[≠] 0) (𝓝 8) :=
  (differenceLimit _ _ _).mp ((secantLimit _ _ _).mpr example5)

theorem checkpoint3 : HasDerivAt (fun x : ℝ => x^2+3*x+2) 5 1 :=
  (((hasDerivAt_pow 2 (1:ℝ)).add ((hasDerivAt_id' (1:ℝ)).const_mul 3)).add_const 2).congr_deriv
    (by norm_num)

theorem example7 :
    (∀ t, secant Real.sin 0 t = Real.sin t/t) ∧
    Tendsto (secant Real.sin 0) (𝓝[≠] 0) (𝓝 1) :=
  ⟨fun t => by simp [secant], (secantLimit _ _ _).mp
    ((Real.hasDerivAt_sin 0).congr_deriv Real.cos_zero)⟩

/-- Velocity in feet per second. -/
theorem checkpoint4 : Tendsto (secant (fun t => -16*t^2+64) 1) (𝓝[≠] 1) (𝓝 (-32)) :=
  (secantLimit _ _ _).mp ((((hasDerivAt_pow 2 (1:ℝ)).const_mul (-16)).add_const 64).congr_deriv
    (by norm_num))

/-- The measured *average* accelerations fall. Convert the original mph
directly to ft/s, avoiding the inconsistent 100 mph row in Table 3.2. -/
def terminalAcceleration (t v : ℝ) := (229.9-v)*(5280/3600)/(19.96-t)

theorem example8 :
    terminalAcceleration 0 0 > terminalAcceleration 3.05 60 ∧
    terminalAcceleration 3.05 60 > terminalAcceleration 5.88 100 ∧
    terminalAcceleration 5.88 100 > terminalAcceleration 14.51 200 ∧
    0 < terminalAcceleration 14.51 200 := by norm_num [terminalAcceleration]

/-- Degrees Fahrenheit per hour at midnight. -/
theorem example9 : HasDerivAt (fun t : ℝ => 0.4*t^2-4*t+70) (-1.6) 3 :=
  ((((hasDerivAt_pow 2 (3:ℝ)).const_mul 0.4).sub
    ((hasDerivAt_id' (3:ℝ)).const_mul 4)).add_const 70).congr_deriv (by norm_num)

def toyProfit (x : ℝ) := x*(-0.01*x+400)-(100*x+10000)

theorem example10 :
    HasDerivAt toyProfit 100 10000 ∧ toyProfit 10000 < toyProfit 10001 := by
  refine ⟨?_, by norm_num [toyProfit]⟩
  exact (((hasDerivAt_id' (10000:ℝ)).mul (lineRate (-0.01) 400 10000)).sub
    (lineRate 100 10000 10000)).congr_deriv (by norm_num)

theorem checkpoint5 :
    let p := fun s : ℝ => -20*s^2+150*s-10
    HasDerivAt p 20 3.25 ∧ p 3.25 < p 3.26 := by
  refine ⟨?_, by norm_num⟩
  exact ((((hasDerivAt_pow 2 (3.25:ℝ)).const_mul (-20)).add
    ((hasDerivAt_id' (3.25:ℝ)).const_mul 150)).sub_const 10).congr_deriv (by norm_num)

/-! ## §3.1. Secants, tangents and derivative limits -/

theorem exercise1 : secant (fun x => 4*x+7) (2) 5 = 4 := by
  norm_num [secant]

theorem exercise2 : secant (fun x => 8*x-3) (-1) 3 = 8 := by
  norm_num [secant]

theorem exercise3 : secant (fun x => x^2+2*x+1) (3) 3.5 = 17/2 := by
  norm_num [secant]

theorem exercise4 : secant (fun x => -x^2+x+2) (0.5) 1.5 = -1 := by
  norm_num [secant]

theorem exercise5 : secant (fun x => 4/(3*x-1)) (1) 3 = -3/4 := by
  norm_num [secant]

theorem exercise6 : secant (fun x => (x-7)/(2*x+1)) (-2) 0 = -5 := by
  norm_num [secant]

theorem exercise7 : secant (fun x => Real.sqrt x) (1) 16 = 1/5 := by
  norm_num [secant,sqrtSixteen]

theorem exercise8 : secant (fun x => Real.sqrt (x-9)) (10) 13 = 1/3 := by
  norm_num [secant,sqrtFour]

theorem cubeRootPower (u p : ℝ) (h : 0 ≤ u) :
    (u^3 : ℝ)^p = u^(3*p) := by
  simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul h 3 p).symm

theorem exercise9 : secant (fun x => x^(1/3:ℝ)+1) 0 8 = 1/4 := by
  have h : (8:ℝ)^(1/3:ℝ)=2 := by
    rw [show (8:ℝ)=2^3 by norm_num,cubeRootPower _ _ (by norm_num)]
    norm_num
  dsimp only [secant]
  rw [h, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
  norm_num

theorem exercise10 : secant (fun x => 6*x^(2/3:ℝ)+2*x^(1/3:ℝ)) 1 27 = 2 := by
  have h (p : ℝ) : (27:ℝ)^p=3^(3*p) := by
    rw [show (27:ℝ)=3^3 by norm_num,cubeRootPower _ _ (by norm_num)]
  dsimp only [secant]
  rw [h (2/3),h (1/3),show (3:ℝ)*(2/3)=2 by norm_num,
    show (3:ℝ)*(1/3)=1 by norm_num,Real.rpow_two,Real.rpow_one]
  norm_num

theorem exercise11 : Tangent (fun x => 3-4*x) (2) (-4) (3) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (((hasDerivAt_id' (2:ℝ)).const_mul 4).const_sub 3).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise12 : Tangent (fun x => x/5+6) (-1) (1/5) (6) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (((hasDerivAt_id' (-1:ℝ)).div_const 5).add_const 6).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise13 : Tangent (fun x => x^2+x) (1) (3) (-1) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact ((hasDerivAt_pow 2 (1:ℝ)).add (hasDerivAt_id' (1:ℝ))).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise14 : Tangent (fun x => 1-x-x^2) (0) (-1) (1) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (((hasDerivAt_id' (0:ℝ)).const_sub 1).sub (hasDerivAt_pow 2 (0:ℝ))).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise15 : Tangent (fun x => 7/x) (3) (-7/9) (14/3) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (reciprocalRate 7 (hasDerivAt_id' (3:ℝ)) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise16 : Tangent (fun x => Real.sqrt (x+8)) (1) (1/6) (17/6) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (((hasDerivAt_id' (1:ℝ)).add_const 8).sqrt (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise17 : Tangent (fun x => 2-3*x^2) (-2) (12) (14) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (((hasDerivAt_pow 2 (-2:ℝ)).const_mul 3).const_sub 2).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise18 : Tangent (fun x => -3/(x-1)) (4) (1/3) (-7/3) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (reciprocalRate (-3) ((hasDerivAt_id' (4:ℝ)).sub_const 1) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise19 : Tangent (fun x => 2/(x+3)) (-4) (-2) (-10) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (reciprocalRate 2 ((hasDerivAt_id' (-4:ℝ)).add_const 3) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise20 : Tangent (fun x => 3/x^2) (3) (-2/9) (1) := by
  refine tangentOf ?_ (by norm_num [sqrtNine])
  exact (reciprocalRate 3 (hasDerivAt_pow 2 (3:ℝ)) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise21 : Tendsto (secant (fun x => 5*x+4) (-1)) (𝓝[≠] (-1)) (𝓝 (5)) := by
  apply (secantLimit _ _ _).mp
  exact (lineRate 5 4 (-1:ℝ)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise22 : Tendsto (secant (fun x => -7*x+1) (3)) (𝓝[≠] (3)) (𝓝 (-7)) := by
  apply (secantLimit _ _ _).mp
  exact (lineRate (-7) 1 (3:ℝ)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise23 : Tendsto (secant (fun x => x^2+9*x) (2)) (𝓝[≠] (2)) (𝓝 (13)) := by
  apply (secantLimit _ _ _).mp
  exact ((hasDerivAt_pow 2 (2:ℝ)).add ((hasDerivAt_id' (2:ℝ)).const_mul 9)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise24 : Tendsto (secant (fun x => 3*x^2-x+2) (1)) (𝓝[≠] (1)) (𝓝 (5)) := by
  apply (secantLimit _ _ _).mp
  exact ((((hasDerivAt_pow 2 (1:ℝ)).const_mul 3).sub (hasDerivAt_id' (1:ℝ))).add_const 2).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise25 : Tendsto (secant (fun x => Real.sqrt x) (4)) (𝓝[≠] (4)) (𝓝 (1/4)) := by
  apply (secantLimit _ _ _).mp
  exact (Real.hasDerivAt_sqrt (by norm_num : (4:ℝ) ≠ 0)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise26 : Tendsto (secant (fun x => Real.sqrt (x-2)) (6)) (𝓝[≠] (6)) (𝓝 (1/4)) := by
  apply (secantLimit _ _ _).mp
  exact (((hasDerivAt_id' (6:ℝ)).sub_const 2).sqrt (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise27 : Tendsto (secant (fun x => 1/x) (2)) (𝓝[≠] (2)) (𝓝 (-1/4)) := by
  apply (secantLimit _ _ _).mp
  exact (reciprocalRate 1 (hasDerivAt_id' (2:ℝ)) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise28 : Tendsto (secant (fun x => 1/(x-3)) (-1)) (𝓝[≠] (-1)) (𝓝 (-1/16)) := by
  apply (secantLimit _ _ _).mp
  exact (reciprocalRate 1 ((hasDerivAt_id' (-1:ℝ)).sub_const 3) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise29 : Tendsto (secant (fun x => 1/x^3) (1)) (𝓝[≠] (1)) (𝓝 (-3)) := by
  apply (secantLimit _ _ _).mp
  exact (reciprocalRate 1 (hasDerivAt_pow 3 (1:ℝ)) (by norm_num)).congr_deriv (by norm_num [sqrtFour,sqrtNine])

theorem exercise30 : Tendsto (secant (fun x => 1/Real.sqrt x) (4)) (𝓝[≠] (4)) (𝓝 (-1/16)) := by
  apply (secantLimit _ _ _).mp
  exact (reciprocalRate 1 (Real.hasDerivAt_sqrt (by norm_num : (4:ℝ) ≠ 0)) (by norm_num [sqrtFour])).congr_deriv (by norm_num [sqrtFour,sqrtNine])

def smallSteps : List ℝ := [0.1,0.01,0.001,0.0001]
def fineSteps : List ℝ := smallSteps ++ [0.00001,0.000001]

theorem exercise31 :
    let f := fun t : ℝ => t^2+3*t+4
    fineSteps.map (fun h => (secant f 1 (1+h),secant f 1 (1-h))) =
      [(5.1,4.9),(5.01,4.99),(5.001,4.999),(5.0001,4.9999),
       (5.00001,4.99999),(5.000001,4.999999)] ∧ Tangent f 1 5 3 := by
  refine ⟨by norm_num [fineSteps,smallSteps,secant],tangentOf ?_ (by norm_num)⟩
  exact (((hasDerivAt_pow 2 (1:ℝ)).add ((hasDerivAt_id' (1:ℝ)).const_mul 3)).add_const 4).congr_deriv
    (by norm_num)

set_option maxHeartbeats 1000000 in
theorem exercise32 :
    let f := fun t : ℝ => (t+1)/(t^2-1)
    fineSteps.map (fun h => (secant f 0 h,secant f 0 (-h))) =
      [(-10/9,-10/11),(-100/99,-100/101),(-1000/999,-1000/1001),
       (-10000/9999,-10000/10001),(-100000/99999,-100000/100001),
       (-1000000/999999,-1000000/1000001)] ∧ Tangent f 0 (-1) (-1) := by
  refine ⟨by norm_num [fineSteps,smallSteps,secant],tangentOf ?_ (by norm_num)⟩
  exact (((hasDerivAt_id' (0:ℝ)).add_const 1).div
    ((hasDerivAt_pow 2 (0:ℝ)).sub_const 1) (by norm_num)).congr_deriv (by norm_num)

/-- Exact entries of the one-sided exponential table, before decimal rounding. -/
theorem exercise33 :
    let f := fun t : ℝ => 10*Real.exp (0.5*t)
    fineSteps.map (fun h => secant f 0 (-h)) =
      fineSteps.map (fun h => 10*(1-Real.exp (-0.5*h))/h) ∧ Tangent f 0 5 10 := by
  constructor
  · apply List.map_congr_left
    intro h _
    simp only [secant, mul_zero, Real.exp_zero, sub_zero, mul_neg,neg_mul,div_neg]
    ring
  · refine tangentOf ?_ (by norm_num)
    exact ((((hasDerivAt_id' (0:ℝ)).const_mul 0.5).exp).const_mul 10).congr_deriv (by norm_num)

def piSamples : List ℝ := [3.1,3.14,3.141,3.1415,3.14159,3.141592]

theorem exercise34 :
    piSamples.map (secant Real.tan Real.pi) =
      piSamples.map (fun t => Real.tan t/(t-Real.pi)) ∧ Tangent Real.tan Real.pi 1 (-Real.pi) := by
  constructor
  · simp [piSamples,secant,Real.tan_pi]
  · refine tangentOf ?_ (by simp [Real.tan_pi])
    have he : Real.tan = (fun t : ℝ => Real.sin t/Real.cos t) := funext Real.tan_eq_sin_div_cos
    rw [he]
    exact ((Real.hasDerivAt_sin Real.pi).div (Real.hasDerivAt_cos Real.pi)
      (by simp)).congr_deriv (by simp)

/-- The formula supplies each table entry as an exact real number. -/
def MotionTable (s q : ℝ → ℝ) (t v : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → difference s t h=q h) ∧
  smallSteps.map (difference s t) = smallSteps.map q ∧
  Tendsto (difference s t) (𝓝[≠] 0) (𝓝 v)

theorem motionTableOf {s q : ℝ → ℝ} {t v : ℝ}
    (h : ∀ h : ℝ, 0 < h → difference s t h=q h) (hd : HasDerivAt s v t) :
    MotionTable s q t v := by
  refine ⟨h,?_,(differenceLimit _ _ _).mp hd⟩
  apply List.map_congr_left
  intro x hx
  apply h
  simp [smallSteps] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> norm_num

theorem exercise35 : MotionTable (fun t => 1/3*t+5) (fun _ => 1/3) 2 (1/3) := by
  refine motionTableOf ?_ (lineRate _ _ _)
  intro h hh
  exact (div_eq_iff hh.ne').mpr (by ring)

theorem exercise36 : MotionTable (fun t => t^2-2*t) (fun h => 2+h) 2 2 := by
  refine motionTableOf ?_ ?_
  · intro h hh; exact (div_eq_iff hh.ne').mpr (by ring)
  · exact ((hasDerivAt_pow 2 (2:ℝ)).sub ((hasDerivAt_id' (2:ℝ)).const_mul 2)).congr_deriv (by norm_num)

theorem exercise37 : MotionTable (fun t => 2*t^3+3) (fun h => 24+12*h+2*h^2) 2 24 := by
  refine motionTableOf ?_ ?_
  · intro h hh; exact (div_eq_iff hh.ne').mpr (by ring)
  · exact (((hasDerivAt_pow 3 (2:ℝ)).const_mul 2).add_const 3).congr_deriv (by norm_num)

theorem exercise38 : MotionTable (fun t => 16/t^2-4/t)
    (fun h => (-12-2*h)/(2+h)^2) 2 (-3) := by
  refine motionTableOf ?_ ?_
  · intro h hh
    unfold difference
    field_simp <;> ring
  · exact ((reciprocalRate 16 (hasDerivAt_pow 2 (2:ℝ)) (by norm_num)).sub
      (reciprocalRate 4 (hasDerivAt_id' (2:ℝ)) (by norm_num))).congr_deriv (by norm_num)

/-! ## Branches, corners and vertical tangents -/

def joinAt (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) := if x < a then u x else v x

theorem onLeft {a x m : ℝ} {u : ℝ → ℝ} (v : ℝ → ℝ) (hx : x<a) (h : HasDerivAt u m x) :
    HasDerivAt (joinAt a u v) m x := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact if_pos (show t<a from ht)

theorem onRight {a x m : ℝ} {v : ℝ → ℝ} (u : ℝ → ℝ) (hx : a<x) (h : HasDerivAt v m x) :
    HasDerivAt (joinAt a u v) m x := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact if_neg (show a<t from ht).not_gt

theorem branchSlopes {a m n : ℝ} {u v : ℝ → ℝ} (hu : HasDerivAt u m a)
    (hv : HasDerivAt v n a) (he : u a=v a) :
    Tendsto (slope (joinAt a u v) a) (𝓝[<] a) (𝓝 m) ∧
    Tendsto (slope (joinAt a u v) a) (𝓝[>] a) (𝓝 n) := by
  constructor
  · apply (hasDerivAt_iff_tendsto_slope_left_right.mp hu).1.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field,slope_def_field]
    simp [joinAt,show x<a from hx,he]
  · apply (hasDerivAt_iff_tendsto_slope_left_right.mp hv).2.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field,slope_def_field]
    simp [joinAt,(show a<x from hx).not_gt]

theorem smoothJoin {a m : ℝ} {u v : ℝ → ℝ} (hu : HasDerivAt u m a)
    (hv : HasDerivAt v m a) (he : u a=v a) :
    HasDerivAt (joinAt a u v) m a :=
  hasDerivAt_iff_tendsto_slope_left_right.mpr (branchSlopes hu hv he)

theorem corner {a m n : ℝ} {u v : ℝ → ℝ} (hu : HasDerivAt u m a)
    (hv : HasDerivAt v n a) (he : u a=v a) (hne : m ≠ n) :
    ¬ DifferentiableAt ℝ (joinAt a u v) a := by
  intro hd
  obtain ⟨hl,hr⟩ := branchSlopes hu hv he
  obtain ⟨hl',hr'⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  exact hne ((tendsto_nhds_unique hl hl').trans (tendsto_nhds_unique hr' hr))

theorem exercise39 :
    let f := joinAt 4 (fun x => 5/4*x+1) (fun x => 1/2*x+4)
    HasDerivAt f (5/4) 1 ∧ HasDerivAt f (1/2) 6 :=
  ⟨onLeft _ (by norm_num : (1:ℝ)<4) (lineRate _ _ _),
   onRight _ (by norm_num : (4:ℝ)<6) (lineRate _ _ _)⟩

/-- 40. Reconstruct the ascending segment through (1,3) with slope three. -/
theorem exercise40 :
    let f := joinAt 1 (fun _ => 3) (fun x => 3*x+0)
    HasDerivAt f 0 (-3) ∧ HasDerivAt f 3 1.5 :=
  ⟨onLeft _ (by norm_num : (-3:ℝ)<1) (hasDerivAt_const _ _),
   onRight _ (by norm_num : (1:ℝ)<1.5) (lineRate _ _ _)⟩

/-- The real signed cube root and its square, including negative inputs. -/
def cubeRoot (x : ℝ) := if x < 0 then -((-x)^(1/3:ℝ)) else x^(1/3:ℝ)

theorem cubeRootCube (x : ℝ) : cubeRoot x ^ 3 = x := by
  have aux (t : ℝ) (ht : 0 ≤ t) : (t^(1/3:ℝ))^3 = t := by
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  unfold cubeRoot
  split_ifs with h
  · rw [show (-((-x)^(1/3:ℝ)))^3= -(((-x)^(1/3:ℝ))^3) by ring, aux (-x) (by linarith),neg_neg]
  · exact aux x (le_of_not_gt h)

/-- If f(x)^3 equals x or x² and f(0)=0, cubing its difference quotient
would give a pole. Multiplying by the vanishing factor contradicts continuity
of arithmetic on finite limits. -/
theorem cubicObstruction (f : ℝ → ℝ) (hf : f 0=0) (k : ℕ) (hk : 0 < k)
    (he : ∀ t : ℝ, (f t)^3*t^k=t^3) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro h
  have hq := (differenceLimit _ _ _).mp h.hasDerivAt
  have hz : Tendsto (fun t : ℝ => t^k) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t^k) 0 := by fun_prop
    simpa [zero_pow hk.ne'] using
      (hc.continuousWithinAt : ContinuousWithinAt _ {(0:ℝ)}ᶜ 0).tendsto
  have hp := (hq.pow 3).mul hz
  have ho : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[≠] 0) (𝓝 ((deriv f 0)^3*0)) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [difference,zero_add,hf,sub_zero,div_pow,div_mul_eq_mul_div,he]
    exact div_self (pow_ne_zero _ ht')
  have hp' := tendsto_nhds_unique ho tendsto_const_nhds
  norm_num at hp'

theorem exercise41 : ¬ DifferentiableAt ℝ cubeRoot 0 := by
  apply cubicObstruction cubeRoot (by norm_num [cubeRoot, Real.zero_rpow]) 2 (by norm_num)
  intro x; rw [cubeRootCube]; ring

theorem exercise42 : ¬ DifferentiableAt ℝ (fun x => (cubeRoot x)^2) 0 := by
  apply cubicObstruction (fun t => (cubeRoot t)^2) (by norm_num [cubeRoot, Real.zero_rpow]) 1 (by norm_num)
  intro x
  rw [show (cubeRoot x ^ 2)^3=(cubeRoot x ^ 3)^2 by ring,cubeRootCube]; ring

theorem exercise43 : ¬ DifferentiableAt ℝ (joinAt 1 (fun _ => 1) (fun t => t)) 1 :=
  corner (hasDerivAt_const _ _) (hasDerivAt_id' _) rfl (by norm_num)

theorem exercise44 : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|/x) 0 := by
  intro hd
  have hr : Tendsto (fun x : ℝ => |x|/x) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : 0 < x := hx
    rw [abs_of_pos h,div_self h.ne']
  have h₀ : Tendsto (fun x : ℝ => |x|/x) (𝓝[>] 0) (𝓝 (|0|/0)) :=
    hd.continuousAt.continuousWithinAt.tendsto
  have h := tendsto_nhds_unique hr h₀
  norm_num at h

theorem exercise45 :
    MotionTable (fun t => 8*t^2-1/16*t^3) (fun h => 61+29/4*h-h^2/16) 4 61 := by
  refine motionTableOf ?_ ?_
  · intro h hh; exact (div_eq_iff hh.ne').mpr (by ring)
  · exact (((hasDerivAt_pow 2 (4:ℝ)).const_mul 8).sub
      ((hasDerivAt_pow 3 (4:ℝ)).const_mul (1/16))).congr_deriv (by norm_num)

theorem exercise46 : MotionTable (fun t => 14*t^2) (fun h => 140+14*h) 5 140 := by
  refine motionTableOf ?_ ?_
  · intro h hh; exact (div_eq_iff hh.ne').mpr (by ring)
  · exact ((hasDerivAt_pow 2 (5:ℝ)).const_mul 14).congr_deriv (by norm_num)

/-- 47. Linear and quadratic interpolants of the two curves. Velocity is in ft/s. -/
theorem exercise47 :
    let f := fun t : ℝ => t
    let g := fun t : ℝ => t^2/4
    g 2 < f 2 ∧ HasDerivAt f 1 3 ∧ HasDerivAt g 1.5 3 ∧
    HasDerivAt f 1 4 ∧ HasDerivAt g 2 4 ∧ f 4 = g 4 :=
  ⟨by norm_num,hasDerivAt_id' _,
   ((hasDerivAt_pow 2 (3:ℝ)).div_const 4).congr_deriv (by norm_num),hasDerivAt_id' _,
   ((hasDerivAt_pow 2 (4:ℝ)).div_const 4).congr_deriv (by norm_num),by norm_num⟩

/-- Marginal cost in hundreds of dollars per jar. The average total cost
at 100 units is separately given by C(100)/100. -/
theorem exercise48 :
    let C := fun x : ℝ => 0.000003*x^3+4*x+300
    MotionTable C (fun h => 4.09+0.0009*h+0.000003*h^2) 100 4.09 ∧ C 100/100=7.03 := by
  refine ⟨motionTableOf ?_ ?_,by norm_num⟩
  · intro h hh; exact (div_eq_iff hh.ne').mpr (by ring)
  · exact ((((hasDerivAt_pow 3 (100:ℝ)).const_mul 0.000003).add
      ((hasDerivAt_id' (100:ℝ)).const_mul 4)).add_const 300).congr_deriv (by norm_num)

theorem exercise49 (x : ℝ) :
    HasDerivAt (fun t => t^3-2*t^2-11*t+12) (3*x^2-4*x-11) x ∧
    (3*x^2-4*x-11=0 ↔ x=(2-Real.sqrt 37)/3 ∨ x=(2+Real.sqrt 37)/3) := by
  constructor
  · exact ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 2)).sub
      ((hasDerivAt_id' x).const_mul 11)).add_const 12).congr_deriv (by norm_num <;> ring)
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 37)
    rw [show 3*x^2-4*x-11=(3*x-2+Real.sqrt 37)*((3*x-2-Real.sqrt 37)/3) by nlinarith,
      mul_eq_zero]
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

theorem exercise50 (x : ℝ) :
    HasDerivAt (fun t => t/(1+t^2)) ((1-x^2)/(1+x^2)^2) x ∧
    ((1-x^2)/(1+x^2)^2 = 0 ↔ x=1 ∨ x= -1) := by
  constructor
  · exact ((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).const_add 1)
      (by positivity)).congr_deriv (by norm_num <;> ring)
  · have hn : (1+x^2)^2 ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hn,show 1-x^2=(1-x)*(x-(-1)) by ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero, show (1=x) ↔ (x=1) from eq_comm]

/-- Fuel consumption in gallons, then gallons per mile. -/
theorem exercise51 :
    let fuel := fun miles : ℝ => miles/30
    fuel 100=10/3 ∧ HasDerivAt fuel (1/30) 100 :=
  ⟨by norm_num,(hasDerivAt_id' (100:ℝ)).div_const 30⟩

theorem exercise52 (x : ℝ) :
    HasDerivAt (fun t => t^4-5*t^2+4) (4*x^3-10*x) x ∧
    ([-2,-0.5,1.7,2.718] : List ℝ).map (fun t => 4*t^3-10*t) =
      [-12,4.5,2.652,53.137160928] := by
  refine ⟨?_,by norm_num⟩
  exact (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 5)).add_const 4).congr_deriv
    (by norm_num <;> ring)

theorem exercise53 (x : ℝ) :
    HasDerivAt (fun t => t^2/(t^2+1)) (2*x/(x^2+1)^2) x ∧
    ([-4,-2,2,4] : List ℝ).map (fun t => 2*t/(t^2+1)^2) = [-8/289,-4/25,4/25,8/289] := by
  refine ⟨?_,by norm_num⟩
  exact ((hasDerivAt_pow 2 x).div ((hasDerivAt_pow 2 x).add_const 1)
    (by positivity)).congr_deriv (by norm_num <;> ring)

/-! ## §3.2. The derivative as a function -/

theorem example11 (x : ℝ) (hx : 0 < x) :
    Tendsto (difference Real.sqrt x) (𝓝[≠] 0) (𝓝 (1/(2*Real.sqrt x))) :=
  (differenceLimit _ _ _).mp (Real.hasDerivAt_sqrt hx.ne')

theorem example11Vertical :
    Tendsto (fun x : ℝ => 1/(2*Real.sqrt x)) (𝓝[>] 0) atTop := by
  have hc : ContinuousAt (fun x : ℝ => 2*Real.sqrt x) 0 := by fun_prop
  have h : Tendsto (fun x : ℝ => 2*Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ => 2*Real.sqrt x) (Set.Ioi 0) 0).tendsto
  have hp : Tendsto (fun x : ℝ => 2*Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨h,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < 2*Real.sqrt x
    exact mul_pos (by norm_num : (0:ℝ)<2) (Real.sqrt_pos.mpr hx)
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp hp

theorem example12 (x : ℝ) :
    Tendsto (difference (fun t => t^2-2*t) x) (𝓝[≠] 0) (𝓝 (2*x-2)) ∧
    (2*x-2 < 0 ↔ x < 1) ∧ (2*x-2=0 ↔ x=1) ∧ (0 < 2*x-2 ↔ 1 < x) := by
  refine ⟨(differenceLimit _ _ _).mp ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv
      (by norm_num <;> ring)
  all_goals constructor <;> intro h <;> linarith

theorem checkpoint6 (x : ℝ) :
    Tendsto (difference (fun t => t^2) x) (𝓝[≠] 0) (𝓝 (2*x)) :=
  (differenceLimit _ _ _).mp ((hasDerivAt_pow 2 x).congr_deriv (by norm_num))

/-- A cubic model for the turning points in the sketch on p. 23. -/
theorem example13 (x : ℝ) :
    HasDerivAt (fun t => -t^3/3+t^2/2+6*t) ((x+2)*(3-x)) x ∧
    (0 < (x+2)*(3-x) ↔ -2 < x ∧ x < 3) ∧
    ((x+2)*(3-x)=0 ↔ x= -2 ∨ x=3) ∧
    ((x+2)*(3-x)<0 ↔ x< -2 ∨ 3<x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((hasDerivAt_pow 3 x).neg.div_const 3).add
      ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_id' x).const_mul 6)).congr_deriv
      (by norm_num <;> ring)
  · constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨hl,hu⟩; nlinarith
  · rw [mul_eq_zero]
    constructor <;> rintro (h|h) <;> first | (left; linarith) | (right; linarith)
  · constructor
    · intro h; by_contra! h'; nlinarith [h'.1,h'.2]
    · rintro (h|h) <;> nlinarith

theorem checkpoint7 (x : ℝ) : HasDerivAt (fun t => t^2-4) (2*x) x ∧
    (0<2*x ↔ 0<x) :=
  ⟨((hasDerivAt_pow 2 x).sub_const 4).congr_deriv (by norm_num),
   by constructor <;> intro h <;> linarith⟩

theorem absoluteCorner : ContinuousAt (fun x : ℝ => |x|) 0 ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  refine ⟨by fun_prop, ?_⟩
  have he : (fun x : ℝ => |x|) = joinAt 0 (fun x => -x) (fun x => x) := by
    funext x
    unfold joinAt
    split_ifs with h
    · exact abs_of_neg h
    · exact abs_of_nonneg (le_of_not_gt h)
  rw [he]
  exact corner (hasDerivAt_id' (0:ℝ)).neg (hasDerivAt_id' (0:ℝ)) (by simp) (by norm_num)

theorem oscillatoryCorner :
    ¬ DifferentiableAt ℝ (fun x : ℝ => x*Real.sin (1/x)) 0 := by
  intro hd
  apply PhysicsDegree.Limits.FunctionLimit.example7
  refine ⟨_, ((differenceLimit _ _ _).mp hd.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  simp only [difference,zero_add,zero_mul,sub_zero]
  field_simp

theorem example14 :
    HasDerivAt (joinAt (-10) (fun t => 1/10*t^2+7/4*t+25/2)
      (fun t => -1/4*t+5/2)) (-1/4) (-10) :=
  smoothJoin ((quadraticRate _ _ _ _).congr_deriv (by norm_num)) (lineRate _ _ _) (by norm_num)

theorem example14Coefficients (b c : ℝ) (position : 10-10*b+c=5) (velocity : b-2= -1/4) :
    b=7/4 ∧ c=25/2 := by constructor <;> linarith

theorem checkpoint8 :
    HasDerivAt (joinAt 3 (fun t => 6*t+(-9)) (fun t => t^2)) 6 3 :=
  smoothJoin (lineRate _ _ _) ((hasDerivAt_pow 2 (3:ℝ)).congr_deriv (by norm_num)) (by norm_num)

/-- A second derivative certificate includes both the exact first derivative
and the defining difference quotient limit of that derivative. -/
def Second (s v : ℝ → ℝ) (x a : ℝ) : Prop :=
  HasDerivAt s (v x) x ∧ Tendsto (difference v x) (𝓝[≠] 0) (𝓝 a)

theorem secondOf {s v : ℝ → ℝ} {x a : ℝ}
    (hs : HasDerivAt s (v x) x) (hv : HasDerivAt v a x) : Second s v x a :=
  ⟨hs,(differenceLimit _ _ _).mp hv⟩

theorem secondDerivative {s v : ℝ → ℝ} {a : ℝ → ℝ}
    (h : ∀ t, Second s v t (a t)) (x : ℝ) : deriv (deriv s) x = a x := by
  have hd : deriv s = v := funext fun t => (h t).1.deriv
  rw [hd]
  exact ((differenceLimit _ _ _).mpr (h x).2).deriv

theorem example15 (x : ℝ) : Second (fun t => 2*t^2-3*t+1) (fun t => 4*t-3) x 4 := by
  refine secondOf ?_ ?_
  · exact ((((hasDerivAt_pow 2 x).const_mul 2).sub
      ((hasDerivAt_id' x).const_mul 3)).add_const 1).congr_deriv (by norm_num <;> ring)
  · exact (((hasDerivAt_id' x).const_mul 4).sub_const 3).congr_deriv (by ring)

theorem checkpoint9 (x : ℝ) : Second (fun t => t^2) (fun t => 2*t) x 2 :=
  secondOf ((hasDerivAt_pow 2 x).congr_deriv (by norm_num))
    (((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring))

theorem example16 (x : ℝ) : Second (fun t => 3*t^2-4*t+1) (fun t => 6*t-4) x 6 := by
  refine secondOf ?_ ?_
  · exact ((((hasDerivAt_pow 2 x).const_mul 3).sub
      ((hasDerivAt_id' x).const_mul 4)).add_const 1).congr_deriv (by norm_num <;> ring)
  · exact (((hasDerivAt_id' x).const_mul 6).sub_const 4).congr_deriv (by ring)

theorem checkpoint10 (x : ℝ) : Second (fun t => t^3) (fun t => 3*t^2) x (6*x) :=
  secondOf ((hasDerivAt_pow 3 x).congr_deriv (by norm_num))
    (((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by norm_num <;> ring))

/-! ## Exercises 54–67. Derivative functions on their natural open domains -/

theorem exercise54 (x : ℝ) : Tendsto (difference (fun _ => 6) x) (𝓝[≠] 0) (𝓝 0) :=
  (differenceLimit _ _ _).mp (hasDerivAt_const _ _)

theorem exercise55 (x : ℝ) :
    Tendsto (difference (fun t => 2-3*t) x) (𝓝[≠] 0) (𝓝 (-3)) :=
  (differenceLimit _ _ _).mp
    ((((hasDerivAt_id' x).const_mul 3).const_sub 2).congr_deriv (by ring))

theorem exercise56 (x : ℝ) :
    Tendsto (difference (fun t => 2*t/7+1) x) (𝓝[≠] 0) (𝓝 (2/7)) :=
  (differenceLimit _ _ _).mp
    (((((hasDerivAt_id' x).const_mul 2).div_const 7).add_const 1).congr_deriv (by ring))

theorem exercise57 (x : ℝ) :
    Tendsto (difference (fun t => 4*t^2) x) (𝓝[≠] 0) (𝓝 (8*x)) :=
  (differenceLimit _ _ _).mp
    (((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by norm_num <;> ring))

theorem exercise58 (x : ℝ) :
    Tendsto (difference (fun t => 5*t-t^2) x) (𝓝[≠] 0) (𝓝 (5-2*x)) :=
  (differenceLimit _ _ _).mp (((hasDerivAt_id' x).const_mul 5).sub
    (hasDerivAt_pow 2 x) |>.congr_deriv (by norm_num <;> ring))

theorem exercise59 (x : ℝ) (hx : 0<x) :
    Tendsto (difference (fun t => Real.sqrt (2*t)) x) (𝓝[≠] 0) (𝓝 (1/Real.sqrt (2*x))) := by
  apply (differenceLimit _ _ _).mp
  exact (((hasDerivAt_id' x).const_mul 2).sqrt (by positivity)).congr_deriv
    (by field_simp <;> ring)

theorem exercise60 (x : ℝ) (hx : 6<x) :
    Tendsto (difference (fun t => Real.sqrt (t-6)) x) (𝓝[≠] 0)
      (𝓝 (1/(2*Real.sqrt (x-6)))) :=
  (differenceLimit _ _ _).mp (((hasDerivAt_id' x).sub_const 6).sqrt (sub_pos.mpr hx).ne')

theorem exercise61 (x : ℝ) (hx : x≠0) :
    Tendsto (difference (fun t => 9/t) x) (𝓝[≠] 0) (𝓝 (-9/x^2)) :=
  (differenceLimit _ _ _).mp ((reciprocalRate 9 (hasDerivAt_id' x) hx).congr_deriv (by ring))

theorem exercise62 (x : ℝ) (hx : x≠0) :
    Tendsto (difference (fun t => t+1/t) x) (𝓝[≠] 0) (𝓝 (1-1/x^2)) :=
  (differenceLimit _ _ _).mp
    (((hasDerivAt_id' x).add (reciprocalRate 1 (hasDerivAt_id' x) hx)).congr_deriv (by ring))

theorem exercise63 (x : ℝ) (hx : 0<x) :
    Tendsto (difference (fun t => 1/Real.sqrt t) x) (𝓝[≠] 0)
      (𝓝 (-1/(2*x*Real.sqrt x))) := by
  apply (differenceLimit _ _ _).mp
  exact (reciprocalRate 1 (Real.hasDerivAt_sqrt hx.ne') (Real.sqrt_pos.mpr hx).ne').congr_deriv
    (by rw [Real.sq_sqrt hx.le]; field_simp <;> ring)

/-- Exercises 64–67 model the shown curves by interpolating their zeros,
extrema and symmetries. Each resulting derivative determines its own graph. -/
theorem exercise64 (x : ℝ) : HasDerivAt (fun t => -t^3+4*t^2-3*t)
    (-3*x^2+8*x-3) x :=
  (((hasDerivAt_pow 3 x).neg.add ((hasDerivAt_pow 2 x).const_mul 4)).sub
    ((hasDerivAt_id' x).const_mul 3)).congr_deriv (by norm_num <;> ring)

theorem exercise65 (x : ℝ) : HasDerivAt (fun t => t^4-4*t^3+10) (4*x^2*(x-3)) x :=
  (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 4)).add_const 10).congr_deriv
    (by norm_num <;> ring)

theorem exercise66 (x : ℝ) : HasDerivAt (fun t => 8*t^2-2*t^4) (8*x*(2-x^2)) x :=
  (((hasDerivAt_pow 2 x).const_mul 8).sub ((hasDerivAt_pow 4 x).const_mul 2)).congr_deriv
    (by norm_num <;> ring)

theorem exercise67 (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x

/-! ## Identifying limits and testing joins -/

theorem exercise68 :
    (fun h : ℝ => ((1+h)^(2/3:ℝ)-1)/h) = difference (fun t => t^(2/3:ℝ)) 1 ∧
    HasDerivAt (fun t : ℝ => t^(2/3:ℝ)) (2/3) 1 := by
  refine ⟨by funext h; simp [difference],?_⟩
  exact (Real.hasDerivAt_rpow_const (x:=1) (p:=2/3) (Or.inl one_ne_zero)).congr_deriv
    (by norm_num)

theorem exercise69 :
    (fun h : ℝ => (3*(2+h)^2+2-14)/h) = difference (fun t => 3*t^2+2) 2 ∧
    HasDerivAt (fun t : ℝ => 3*t^2+2) 12 2 :=
  ⟨by funext h; norm_num [difference],
   (((hasDerivAt_pow 2 (2:ℝ)).const_mul 3).add_const 2).congr_deriv (by norm_num)⟩

theorem exercise70 :
    (fun h : ℝ => (Real.cos (Real.pi+h)+1)/h) = difference Real.cos Real.pi ∧
    HasDerivAt Real.cos 0 Real.pi :=
  ⟨by funext h; simp [difference],(Real.hasDerivAt_cos Real.pi).congr_deriv (by simp)⟩

theorem exercise71 :
    (fun h : ℝ => ((2+h)^4-16)/h) = difference (fun t => t^4) 2 ∧
    HasDerivAt (fun t : ℝ => t^4) 32 2 :=
  ⟨by funext h; norm_num [difference],(hasDerivAt_pow 4 (2:ℝ)).congr_deriv (by norm_num)⟩

theorem exercise72 :
    (fun h : ℝ => (2*(3+h)^2-(3+h)-15)/h) = difference (fun t => 2*t^2-t) 3 ∧
    HasDerivAt (fun t : ℝ => 2*t^2-t) 11 3 :=
  ⟨by funext h; norm_num [difference],
   (((hasDerivAt_pow 2 (3:ℝ)).const_mul 2).sub (hasDerivAt_id' (3:ℝ))).congr_deriv
    (by norm_num)⟩

theorem exercise73 :
    (fun h : ℝ => (Real.exp h-1)/h) = difference Real.exp 0 ∧ HasDerivAt Real.exp 1 0 :=
  ⟨by funext h; simp [difference],(Real.hasDerivAt_exp 0).congr_deriv Real.exp_zero⟩

/-- At each join the two formulas agree in value, so either branch
may include the join itself. For 74 the left branch is used only for x ≥ 0. -/
theorem exercise74 :
    ¬ DifferentiableAt ℝ (joinAt 1 (fun t => 2*Real.sqrt t) (fun t => 3*t-1)) 1 := by
  exact corner ((Real.hasDerivAt_sqrt (by norm_num : (1:ℝ) ≠ 0)).const_mul 2)
    (((hasDerivAt_id' (1:ℝ)).const_mul 3).sub_const 1) (by norm_num) (by norm_num)

theorem exercise75 :
    ¬ DifferentiableAt ℝ (joinAt 1 (fun _ => 3) (fun t => 3*t)) 1 :=
  corner (hasDerivAt_const _ _) ((hasDerivAt_id' (1:ℝ)).const_mul 3)
    (by norm_num) (by norm_num)

theorem exercise76 :
    ¬ DifferentiableAt ℝ (joinAt 1 (fun t => -t^2+2) (fun t => t)) 1 :=
  corner ((hasDerivAt_pow 2 (1:ℝ)).neg.add_const 2) (hasDerivAt_id' _)
    (by norm_num) (by norm_num)

theorem exercise77 :
    ¬ DifferentiableAt ℝ (joinAt 1 (fun t => 2*t) (fun t => 2/t)) 1 :=
  corner ((hasDerivAt_id' (1:ℝ)).const_mul 2)
    (reciprocalRate 2 (hasDerivAt_id' (1:ℝ)) one_ne_zero)
    (by norm_num) (by norm_num)

theorem joinContinuous {a : ℝ} {u v : ℝ → ℝ} (hu : ContinuousAt u a)
    (hv : ContinuousAt v a) (he : u a = v a) :
    ContinuousAt (joinAt a u v) a := by
  change Tendsto _ _ (𝓝 (joinAt a u v a))
  have hz : joinAt a u v a=v a := if_neg (lt_irrefl _)
  rw [hz,← nhdsLT_sup_nhdsGE,tendsto_sup]
  constructor
  · rw [← he]
    apply (hu.continuousWithinAt : ContinuousWithinAt u (Set.Iio a) a).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_pos (show x<a from hx)).symm
  · apply (hv.continuousWithinAt : ContinuousWithinAt v (Set.Ici a) a).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_neg (show a≤x from hx).not_gt).symm

/-- 78. Local reconstruction at the missing point (4,2) and the marked
join (−1,4). The unequal slopes at −1 are a modeling choice. In general
the raster drawing alone cannot establish exact tangency. -/
theorem exercise78 :
    Tendsto (fun x : ℝ => 2-4*(x-4)) (𝓝[≠] 4) (𝓝 2) ∧
    let j := joinAt (-1) (fun t => 3*t+7) (fun t => 2*t+6)
    ContinuousAt j (-1) ∧ ¬ DifferentiableAt ℝ j (-1) := by
  refine ⟨?_,joinContinuous (by fun_prop) (by fun_prop) (by norm_num),
    corner (lineRate _ _ _) (lineRate _ _ _) (by norm_num) (by norm_num)⟩
  have hc : ContinuousAt (fun x : ℝ => 2-4*(x-4)) 4 := by fun_prop
  simpa using (hc.continuousWithinAt : ContinuousWithinAt _ {(4:ℝ)}ᶜ 4).tendsto

/-- 79. A displaced point at x=1 and a corner at x=2. -/
theorem exercise79 :
    let f := fun t : ℝ => if t=1 then 2 else 1+|t-1|
    let j := joinAt 2 (fun t => 2.5*t+(-1.5)) (fun t => -1.5*t+6.5)
    Tendsto f (𝓝[≠] 1) (𝓝 1) ∧ ¬ ContinuousAt f 1 ∧
      ContinuousAt j 2 ∧ ¬ DifferentiableAt ℝ j 2 := by
  let f := fun t : ℝ => if t=1 then 2 else 1+|t-1|
  have h : Tendsto f (𝓝[≠] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => 1+|x-1|) 1 := by fun_prop
    have hl := (hc.continuousWithinAt : ContinuousWithinAt _ {(1:ℝ)}ᶜ 1).tendsto
    norm_num at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [f,show x ≠ 1 from hx]
  refine ⟨h,?_,joinContinuous (by fun_prop) (by fun_prop) (by norm_num),
    corner (lineRate _ _ _) (lineRate _ _ _) (by norm_num) (by norm_num)⟩
  intro hc
  have he := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num at he

def midRight := joinAt 2 (fun t => -1*t+3) (fun t => 2*t+(-3))
def graph80 := joinAt 0 (fun t => 1*t+3) midRight

theorem exercise80 :
    HasDerivAt graph80 1 (-0.5) ∧ ¬ DifferentiableAt ℝ graph80 0 ∧
    HasDerivAt graph80 (-1) 1 ∧ ¬ DifferentiableAt ℝ graph80 2 ∧
    HasDerivAt graph80 2 3 := by
  have hm : HasDerivAt midRight (-1) 0 :=
    onLeft _ (by norm_num : (0:ℝ)<2) (lineRate _ _ _)
  refine ⟨onLeft _ (by norm_num : (-0.5:ℝ)<0) (lineRate _ _ _),
    corner (lineRate _ _ _) hm (by norm_num [midRight,joinAt]) (by norm_num),
    onRight _ (by norm_num : (0:ℝ)<1) (onLeft _ (by norm_num : (1:ℝ)<2) (lineRate _ _ _)),
    ?_, onRight _ (by norm_num : (0:ℝ)<3) (onRight _ (by norm_num : (2:ℝ)<3) (lineRate _ _ _))⟩
  intro h
  have hc : ¬ DifferentiableAt ℝ midRight 2 :=
    corner (lineRate _ _ _) (lineRate _ _ _) (by norm_num) (by norm_num)
  apply hc
  suffices hh : HasDerivAt midRight (deriv graph80 2) 2 from hh.differentiableAt
  apply h.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<2)] with t ht
  exact (if_neg (show 0<t from ht).not_gt).symm

theorem exercise81 (x : ℝ) : Second (fun t => 2-3*t) (fun _ => -3) x 0 :=
  secondOf ((differenceLimit _ _ _).mpr (exercise55 x)) (hasDerivAt_const _ _)

theorem exercise82 (x : ℝ) : Second (fun t => 4*t^2) (fun t => 8*t) x 8 :=
  secondOf ((differenceLimit _ _ _).mpr (exercise57 x))
    (((hasDerivAt_id' x).const_mul 8).congr_deriv (by norm_num))

theorem exercise83 (x : ℝ) (hx : x ≠ 0) :
    Second (fun t => t+1/t) (fun t => 1-1/t^2) x (2/x^3) := by
  refine secondOf ((differenceLimit _ _ _).mpr (exercise62 x hx)) ?_
  exact ((reciprocalRate 1 (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)).const_sub 1).congr_deriv
    (by norm_num; field_simp <;> ring)

theorem exercise84 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => -5/t) (5/x^2) x :=
  (reciprocalRate (-5) (hasDerivAt_id' x) hx).congr_deriv (by ring)

theorem exercise85 (x : ℝ) :
    HasDerivAt (fun t => 3*t^2+2*t+4) (6*x+2) x :=
  (quadraticRate 3 2 4 x).congr_deriv (by ring)

theorem exercise86 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t+3*t) (1/(2*Real.sqrt x)+3) x :=
  ((Real.hasDerivAt_sqrt hx.ne').add ((hasDerivAt_id' x).const_mul 3)).congr_deriv (by ring)

theorem exercise87 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => 1/Real.sqrt (2*t)) (-1/(Real.sqrt (2*x))^3) x := by
  have h := (differenceLimit _ _ _).mpr (exercise59 x hx)
  exact (reciprocalRate 1 h (by positivity)).congr_deriv (by field_simp <;> ring)

theorem exercise88 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => 1+t+1/t) (1-1/x^2) x :=
  (((hasDerivAt_id' x).const_add 1).add
    (reciprocalRate 1 (hasDerivAt_id' x) hx)).congr_deriv (by ring)

theorem exercise89 (x : ℝ) : HasDerivAt (fun t => t^3+1) (3*x^2) x :=
  ((hasDerivAt_pow 3 x).add_const 1).congr_deriv (by norm_num)

/-! ## Average and instantaneous rates
Each increment in the numerator is recovered from the finite rate by
multiplication by the input change. The units are stated in each application.
For discrete counts, the derivative concerns a real-valued interpolation.
-/

theorem interpretRate {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt f d a) :
    (∀ h : ℝ, h ≠ 0 → difference f a h*h=f (a+h)-f a) ∧
    Tendsto (difference f a) (𝓝[≠] 0) (𝓝 d) :=
  ⟨fun h hh => div_mul_cancel₀ _ hh,(differenceLimit _ _ _).mp hd⟩

/-- 90. Average and instantaneous change in people per year. -/
theorem exercise90 (population : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt population rate x) :
    (∀ h : ℝ, h ≠ 0 → difference population x h*h=population (x+h)-population x) ∧
    Tendsto (difference population x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

/-- 91. Average and instantaneous change in thousands of dollars per additional customer. -/
theorem exercise91 (spending : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt spending rate x) :
    (∀ h : ℝ, h ≠ 0 → difference spending x h*h=spending (x+h)-spending x) ∧
    Tendsto (difference spending x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

/-- 92. Average and instantaneous change in thousands of dollars per additional radio. -/
theorem exercise92 (cost : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt cost rate x) :
    (∀ h : ℝ, h ≠ 0 → difference cost x h*h=cost (x+h)-cost x) ∧
    Tendsto (difference cost x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

/-- 93. Average and instantaneous change in percentage points per study hour. -/
theorem exercise93 (grade : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt grade rate x) :
    (∀ h : ℝ, h ≠ 0 → difference grade x h*h=grade (x+h)-grade x) ∧
    Tendsto (difference grade x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

/-- 94. Average and instantaneous change in dollars per year since 1990. -/
theorem exercise94 (bookPrice : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt bookPrice rate x) :
    (∀ h : ℝ, h ≠ 0 → difference bookPrice x h*h=bookPrice (x+h)-bookPrice x) ∧
    Tendsto (difference bookPrice x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

/-- 95. Average and instantaneous change in pressure units per foot of elevation. -/
theorem exercise95 (pressure : ℝ → ℝ) (x rate : ℝ) (hd : HasDerivAt pressure rate x) :
    (∀ h : ℝ, h ≠ 0 → difference pressure x h*h=pressure (x+h)-pressure x) ∧
    Tendsto (difference pressure x) (𝓝[≠] 0) (𝓝 rate) := interpretRate hd

def left96 (x : ℝ) := 2/(2-x)
def right96 (x : ℝ) := 2+(x-2)^2*(x-1)
def curve96 := joinAt 1 left96 right96

theorem left96Rate (x : ℝ) (hx : x ≤ 1) :
    HasDerivAt left96 (2/(2-x)^2) x :=
  (reciprocalRate 2 ((hasDerivAt_id' x).const_sub 2)
    (show 2-x ≠ 0 by linarith)).congr_deriv (by ring)

theorem right96Rate (x : ℝ) :
    HasDerivAt right96 ((x-2)*(3*x-4)) x :=
  (((((hasDerivAt_id' x).sub_const 2).pow 2).mul
    ((hasDerivAt_id' x).sub_const 1)).const_add 2).congr_deriv (by norm_num <;> ring)

/-- One explicit graph satisfying all six constraints, continuous even at the corner. -/
theorem exercise96 :
    (∀ x : ℝ, -2 ≤ x → x < 1 → 0 < deriv curve96 x) ∧
    deriv curve96 2 = 0 ∧ (∀ x : ℝ, 2 < x → 0 < deriv curve96 x) ∧
    curve96 2 = 2 ∧ curve96 0 = 1 ∧ Tendsto curve96 atBot (𝓝 0) ∧
    Tendsto curve96 atTop atTop ∧ ¬ DifferentiableAt ℝ curve96 1 := by
  refine ⟨?_,?_,?_,by norm_num [curve96,joinAt,right96],by norm_num [curve96,joinAt,left96],
    ?_,?_,?_⟩
  · intro x _ hx
    unfold curve96
    rw [(onLeft right96 hx (left96Rate x hx.le)).deriv]
    exact div_pos (by norm_num) (sq_pos_of_pos (by linarith))
  · unfold curve96
    rw [(onRight left96 (by norm_num : (1:ℝ)<2) (right96Rate 2)).deriv]
    norm_num
  · intro x hx
    unfold curve96
    rw [(onRight left96 (by linarith : 1<x) (right96Rate x)).deriv]
    exact mul_pos (by linarith) (by linarith)
  · have h : Tendsto (fun x : ℝ => 2-x) atBot atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_le_atBot (2-b)] with x hx
      linarith
    apply (h.const_div_atTop 2).congr'
    filter_upwards [eventually_lt_atBot (1:ℝ)] with x hx
    simp [curve96,joinAt,hx,left96]
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (3:ℝ),eventually_ge_atTop b] with x hx hb
    simp only [curve96,joinAt,if_neg (show ¬ x<1 by linarith),right96]
    have h : 1 ≤ (x-2)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ x-1)]
  · exact corner (left96Rate 1 le_rfl) (right96Rate 1)
      (by norm_num [left96,right96]) (by norm_num)

/-- 97. Degrees Fahrenheit per foot. The tangent predicts a drop of 0.1°F
for one additional foot near 1000 ft. This is a local linear prediction. -/
theorem exercise97 (T : ℝ → ℝ) (h : HasDerivAt T (-0.1) 1000) :
    Tendsto (difference T 1000) (𝓝[≠] 0) (𝓝 (-0.1)) ∧
    deriv T 1000*(1001-1000)= -0.1 :=
  ⟨(interpretRate h).2,by rw [h.deriv]; norm_num⟩

/-- 98. Average and marginal profit in thousands of dollars per item.
The tangent increment for item 31 is converted to ordinary dollars. -/
theorem exercise98 (P : ℝ → ℝ) (a b : ℝ) (hab : a<b) (h : HasDerivAt P 5 30) :
    secant P a b*(b-a)=P b-P a ∧
    Tendsto (difference P 30) (𝓝[≠] 0) (𝓝 5) ∧ 1000*deriv P 30*(31-30)=5000 :=
  ⟨div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'),(interpretRate h).2,by rw [h.deriv]; norm_num⟩

/-- A logistic interpolation of the outbreak, with 25,000 cumulative cases
at week two and a limiting count of 50,000. It is not a unique fit. -/
def outbreak (t : ℝ) := 50000/(1+Real.exp (3-1.5*t))

def weeklyCases (t : ℝ) :=
  75000*Real.exp (3-1.5*t)/(1+Real.exp (3-1.5*t))^2

/-- The modeled weekly incidence peaks at week two, then falls toward zero. -/
theorem exercise99 (t : ℝ) :
    HasDerivAt outbreak (weeklyCases t) t ∧ 0 < weeklyCases t ∧
    weeklyCases t ≤ weeklyCases 2 ∧ weeklyCases 2 = 18750 ∧
    Tendsto outbreak atTop (𝓝 50000) ∧ Tendsto weeklyCases atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => 3-1.5*x) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop ((3-b)/1.5)] with x hx
    have hbound := (div_le_iff₀ (by norm_num : (0:ℝ)<1.5)).mp hx
    linarith only [hbound]
  have hx := Real.tendsto_exp_atBot.comp he
  refine ⟨?_,by unfold weeklyCases; positivity,?_,by norm_num [weeklyCases],?_,?_⟩
  · have hd := ((((hasDerivAt_id' t).const_mul 1.5).const_sub 3).exp).const_add 1
    unfold outbreak weeklyCases
    exact (reciprocalRate 50000 hd (by positivity)).congr_deriv (by ring)
  · unfold weeklyCases
    rw [div_le_iff₀ (by positivity : 0 < (1+Real.exp (3-1.5*t))^2)]
    norm_num
    nlinarith [sq_nonneg (Real.exp (3-1.5*t)-1)]
  · have hc : ContinuousAt (fun z : ℝ => 50000/(1+z)) 0 := by fun_prop (disch := norm_num)
    unfold outbreak
    simpa [Function.comp_def] using hc.tendsto.comp hx
  · have hc : ContinuousAt (fun z : ℝ => 75000*z/(1+z)^2) 0 := by fun_prop (disch := norm_num)
    unfold weeklyCases
    simpa [Function.comp_def] using hc.tendsto.comp hx

/-! ## Saturn V. Height models in metres for elapsed time in seconds -/

/-- 100. Velocity in metres per second is the limiting average height change. -/
theorem exercise100 (height : ℝ → ℝ) (t v : ℝ) :
    HasDerivAt height v t ↔ Tendsto (difference height t) (𝓝[≠] 0) (𝓝 v) :=
  differenceLimit height t v

def heights : List ℝ := [0,2,4,13,25,32]

def velocityEstimates (a b c d e f : ℝ) : List ℝ :=
  [b-a,((b-a)+(c-b))/2,((c-b)+(d-c))/2,((d-c)+(e-d))/2,((e-d)+(f-e))/2,f-e]

/-- Endpoints use one interval, interior samples average the adjacent slopes. -/
theorem exercise101 : velocityEstimates 0 2 4 13 25 32 = [2,2,5.5,10.5,9.5,7] := by
  norm_num [velocityEstimates]

def lineFit (t : ℝ) := 7.229*t-4.905
def quadraticFit (t : ℝ) := 1.429*t^2+0.0857*t-0.1429
def cubicModel (c t : ℝ) := c*t^3+2.956*t^2-2.705*t+0.4683

theorem exercise102 (t : ℝ) : HasDerivAt lineFit 7.229 t :=
  (((hasDerivAt_id' t).const_mul 7.229).sub_const 4.905).congr_deriv (by ring)

theorem exercise103 (t : ℝ) : HasDerivAt quadraticFit (2.858*t+0.0857) t :=
  ((((hasDerivAt_pow 2 t).const_mul 1.429).add
    ((hasDerivAt_id' t).const_mul 0.0857)).sub_const 0.1429).congr_deriv (by norm_num <;> ring)

theorem cubicVelocity (c t : ℝ) :
    HasDerivAt (cubicModel c) (3*c*t^2+5.912*t-2.705) t :=
  (((((hasDerivAt_pow 3 t).const_mul c).add ((hasDerivAt_pow 2 t).const_mul 2.956)).sub
    ((hasDerivAt_id' t).const_mul 2.705)).add_const 0.4683).congr_deriv (by norm_num <;> ring)

theorem exercise104 (t : ℝ) : HasDerivAt (cubicModel 0.2037) (0.6111*t^2+5.912*t-2.705) t :=
  (cubicVelocity _ _).congr_deriv (by ring)

def residualSquares (f : ℝ → ℝ) :=
  (f 0)^2+(f 1-2)^2+(f 2-4)^2+(f 3-13)^2+(f 4-25)^2+(f 5-32)^2

set_option maxHeartbeats 1000000 in
/-- The sign in the printed cubic matters. The quadratic wins among the
three printed fits. Changing just the cubic sign beats the quadratic. -/
theorem exercise104Comparison :
    residualSquares (cubicModel (-0.2037)) < residualSquares quadraticFit ∧
    residualSquares quadraticFit < residualSquares lineFit ∧
    residualSquares lineFit < residualSquares (cubicModel 0.2037) := by
  norm_num [residualSquares,cubicModel,quadraticFit,lineFit]

/-- Acceleration in metres per second squared, using the printed coefficients. -/
theorem exercise105 (t : ℝ) :
    Second lineFit (fun _ => 7.229) t 0 ∧
    Second quadraticFit (fun u => 2.858*u+0.0857) t 2.858 ∧
    Second (cubicModel 0.2037) (fun u => 0.6111*u^2+5.912*u-2.705) t (1.2222*t+5.912) := by
  refine ⟨secondOf (exercise102 t) (hasDerivAt_const _ _),
    secondOf (exercise103 t) (lineRate _ _ _),secondOf (exercise104 t) ?_⟩
  exact ((((hasDerivAt_pow 2 t).const_mul 0.6111).add
    ((hasDerivAt_id' t).const_mul 5.912)).sub_const 2.705).congr_deriv (by norm_num <;> ring)

end PhysicsDegree.Derivatives.Definition
end
