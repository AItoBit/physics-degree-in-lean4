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
namespace PhysicsDegree.Derivatives.Implicit

open Real

theorem implicitZero {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a)
    (curve : ∀ᶠ t in 𝓝 a, f t = 0) : d = 0 := by
  have hc : HasDerivAt f 0 a := (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq curve
  exact h.unique hc

theorem example68 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t ^ 2) + ((y t) ^ 2)) - 25) = 0) :
    x+y x*m = 0 := by
  have h : HasDerivAt (fun t : ℝ => (((t ^ 2) + ((y t) ^ 2)) - 25))
      ((((2 * x^1 * 1) + (2 * (y x)^1 * m)) - 0)) x := by
    convert ((((hasDerivAt_id' x).pow 2).add (hy.pow 2)).sub (hasDerivAt_const x (25 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem example69 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((((t ^ 3) * (sin (y t))) + (y t)) - (4 * t)) - 3) = 0) :
    (x^3*cos (y x)+1)*m = 4-3*x^2*sin (y x) := by
  have h : HasDerivAt (fun t : ℝ => (((((t ^ 3) * (sin (y t))) + (y t)) - (4 * t)) - 3))
      ((((((3 * x^2 * 1) * (sin (y x)) + (x ^ 3) * (cos (y x) * m)) + m) - (0 * x + 4 * 1)) - 0)) x := by
    convert ((((((hasDerivAt_id' x).pow 3).mul (hy.sin)).add hy).sub ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))).sub (hasDerivAt_const x (3 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem checkpoint48 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : cos (y x) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, ((((4 * (t ^ 5)) + (tan (y t))) - ((y t) ^ 2)) - (5 * t)) = 0) :
    (1/cos (y x)^2-2*y x)*m = 5-20*x^4 := by
  have h : HasDerivAt (fun t : ℝ => ((((4 * (t ^ 5)) + (tan (y t))) - ((y t) ^ 2)) - (5 * t)))
      (((((0 * (x ^ 5) + 4 * (5 * x^4 * 1)) + (1/(cos (y x))^2 * m)) - (2 * (y x)^1 * m)) - (0 * x + 5 * 1))) x := by
    convert (((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 5)).add ((Real.hasDerivAt_tan (x := (y x)) h1).comp x hy)).sub (hy.pow 2)).sub ((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem example72 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((y t) ^ 3) + (t ^ 3)) - ((3 * t) * (y t))) = 0) :
    (3*y x^2-3*x)*m = 3*y x-3*x^2 := by
  have h : HasDerivAt (fun t : ℝ => ((((y t) ^ 3) + (t ^ 3)) - ((3 * t) * (y t))))
      ((((3 * (y x)^2 * m) + (3 * x^2 * 1)) - ((0 * x + 3 * 1) * (y x) + (3 * x) * m))) x := by
    convert (((hy.pow 3).add ((hasDerivAt_id' x).pow 3)).sub (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).mul hy)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem example73 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((4 * (t ^ 2)) + ((y t) ^ 2)) - 100) = 0) :
    4*x+y x*m = 0 := by
  have h : HasDerivAt (fun t : ℝ => (((4 * (t ^ 2)) + ((y t) ^ 2)) - 100))
      ((((0 * (x ^ 2) + 4 * (2 * x^1 * 1)) + (2 * (y x)^1 * m)) - 0)) x := by
    convert ((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hy.pow 2)).sub (hasDerivAt_const x (100 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise300 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t ^ 2) - ((y t) ^ 2)) - 4) = 0) :
    y x*m = x := by
  have h : HasDerivAt (fun t : ℝ => (((t ^ 2) - ((y t) ^ 2)) - 4))
      ((((2 * x^1 * 1) - (2 * (y x)^1 * m)) - 0)) x := by
    convert ((((hasDerivAt_id' x).pow 2).sub (hy.pow 2)).sub (hasDerivAt_const x (4 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise301 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((6 * (t ^ 2)) + (3 * ((y t) ^ 2))) - 12) = 0) :
    y x*m = -2*x := by
  have h : HasDerivAt (fun t : ℝ => (((6 * (t ^ 2)) + (3 * ((y t) ^ 2))) - 12))
      ((((0 * (x ^ 2) + 6 * (2 * x^1 * 1)) + (0 * ((y x) ^ 2) + 3 * (2 * (y x)^1 * m))) - 0)) x := by
    convert ((((hasDerivAt_const x (6 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add ((hasDerivAt_const x (3 : ℝ)).mul (hy.pow 2))).sub (hasDerivAt_const x (12 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise302 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 2) * (y t)) - (y t)) + 7) = 0) :
    (1-x^2)*m = 2*x*y x := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 2) * (y t)) - (y t)) + 7))
      (((((2 * x^1 * 1) * (y x) + (x ^ 2) * m) - m) + 0)) x := by
    convert (((((hasDerivAt_id' x).pow 2).mul hy).sub hy).add (hasDerivAt_const x (7 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise303 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((3 * (t ^ 3)) + ((9 * t) * ((y t) ^ 2))) - (5 * (t ^ 3))) = 0) :
    18*x*y x*m = 6*x^2-9*y x^2 := by
  have h : HasDerivAt (fun t : ℝ => (((3 * (t ^ 3)) + ((9 * t) * ((y t) ^ 2))) - (5 * (t ^ 3))))
      ((((0 * (x ^ 3) + 3 * (3 * x^2 * 1)) + ((0 * x + 9 * 1) * ((y x) ^ 2) + (9 * x) * (2 * (y x)^1 * m))) - (0 * (x ^ 3) + 5 * (3 * x^2 * 1)))) x := by
    convert ((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).add (((hasDerivAt_const x (9 : ℝ)).mul (hasDerivAt_id' x)).mul (hy.pow 2))).sub ((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 3))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise304 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t * (y t)) - (cos (t * (y t)))) - 1) = 0) :
    (1+sin (x*y x))*(y x+x*m) = 0 := by
  have h : HasDerivAt (fun t : ℝ => (((t * (y t)) - (cos (t * (y t)))) - 1))
      ((((1 * (y x) + x * m) - (-sin (x * (y x)) * (1 * (y x) + x * m))) - 0)) x := by
    convert ((((hasDerivAt_id' x).mul hy).sub (((hasDerivAt_id' x).mul hy).cos)).sub (hasDerivAt_const x (1 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise305 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : (x + 4) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, ((((y t) * (sqrt (t + 4))) - (t * (y t))) - 8) = 0) :
    (√(x+4)-x)*m = y x-y x*(1/(2*√(x+4))) := by
  have h : HasDerivAt (fun t : ℝ => ((((y t) * (sqrt (t + 4))) - (t * (y t))) - 8))
      ((((m * (sqrt (x + 4)) + (y x) * ((1 + 0) / (2 * √((x + 4))))) - (1 * (y x) + x * m)) - 0)) x := by
    convert (((hy.mul (((hasDerivAt_id' x).add (hasDerivAt_const x (4 : ℝ))).sqrt h1)).sub ((hasDerivAt_id' x).mul hy)).sub (hasDerivAt_const x (8 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise306 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((-t) * (y t)) - 2) - (t / 7)) = 0) :
    x*m = -y x-1/7 := by
  have h : HasDerivAt (fun t : ℝ => ((((-t) * (y t)) - 2) - (t / 7)))
      (((((-1) * (y x) + (-x) * m) - 0) - ((1 * 7 - x * 0) / 7^2))) x := by
    convert (((((hasDerivAt_id' x).neg).mul hy).sub (hasDerivAt_const x (2 : ℝ))).sub ((hasDerivAt_id' x).div (hasDerivAt_const x (7 : ℝ)) (by norm_num))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise307 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((y t) * (sin (t * (y t)))) - ((y t) ^ 2)) - 2) = 0) :
    (sin (x*y x)+x*y x*cos (x*y x)-2*y x)*m = -(y x^2*cos (x*y x)) := by
  have h : HasDerivAt (fun t : ℝ => ((((y t) * (sin (t * (y t)))) - ((y t) ^ 2)) - 2))
      ((((m * (sin (x * (y x))) + (y x) * (cos (x * (y x)) * (1 * (y x) + x * m))) - (2 * (y x)^1 * m)) - 0)) x := by
    convert (((hy.mul (((hasDerivAt_id' x).mul hy).sin)).sub (hy.pow 2)).sub (hasDerivAt_const x (2 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise308 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t * (y t)) ^ 2) + (3 * t)) - ((y t) ^ 2)) = 0) :
    (2*y x-2*x^2*y x)*m = 2*x*y x^2+3 := by
  have h : HasDerivAt (fun t : ℝ => ((((t * (y t)) ^ 2) + (3 * t)) - ((y t) ^ 2)))
      ((((2 * (x * (y x))^1 * (1 * (y x) + x * m)) + (0 * x + 3 * 1)) - (2 * (y x)^1 * m))) x := by
    convert (((((hasDerivAt_id' x).mul hy).pow 2).add ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))).sub (hy.pow 2)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise309 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 3) * (y t)) + (t * ((y t) ^ 3))) + 8) = 0) :
    (x^3+3*x*y x^2)*m = -(3*x^2*y x+y x^3) := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 3) * (y t)) + (t * ((y t) ^ 3))) + 8))
      (((((3 * x^2 * 1) * (y x) + (x ^ 3) * m) + (1 * ((y x) ^ 3) + x * (3 * (y x)^2 * m))) + 0)) x := by
    convert (((((hasDerivAt_id' x).pow 3).mul hy).add ((hasDerivAt_id' x).mul (hy.pow 3))).add (hasDerivAt_const x (8 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise310 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 4) * (y t)) - (t * ((y t) ^ 3))) + 2) = 0) :
    (x^4-3*x*y x^2)*m = y x^3-4*x^3*y x := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 4) * (y t)) - (t * ((y t) ^ 3))) + 2))
      (((((4 * x^3 * 1) * (y x) + (x ^ 4) * m) - (1 * ((y x) ^ 3) + x * (3 * (y x)^2 * m))) + 0)) x := by
    convert (((((hasDerivAt_id' x).pow 4).mul hy).sub ((hasDerivAt_id' x).mul (hy.pow 3))).add (hasDerivAt_const x (2 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise311 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 2) * ((y t) ^ 2)) + ((5 * t) * (y t))) - 14) = 0) :
    (2*x^2*y x+5*x)*m = -(2*x*y x^2+5*y x) := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 2) * ((y t) ^ 2)) + ((5 * t) * (y t))) - 14))
      (((((2 * x^1 * 1) * ((y x) ^ 2) + (x ^ 2) * (2 * (y x)^1 * m)) + ((0 * x + 5 * 1) * (y x) + (5 * x) * m)) - 0)) x := by
    convert (((((hasDerivAt_id' x).pow 2).mul (hy.pow 2)).add (((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x)).mul hy)).sub (hasDerivAt_const x (14 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise312 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : cos (x * (y x)) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, ((tan (t * (y t))) - (y t)) = 0) :
    (1/cos (x*y x)^2)*(y x+x*m) = m := by
  have h : HasDerivAt (fun t : ℝ => ((tan (t * (y t))) - (y t)))
      (((1/(cos (x * (y x)))^2 * (1 * (y x) + x * m)) - m)) x := by
    convert (((Real.hasDerivAt_tan (x := (x * (y x))) h1).comp x ((hasDerivAt_id' x).mul hy)).sub hy) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise313 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t * ((y t) ^ 2)) + (sin (π * (y t)))) - (2 * (t ^ 2))) - 10) = 0) :
    (2*x*y x+π*cos (π*y x))*m = 4*x-y x^2 := by
  have h : HasDerivAt (fun t : ℝ => ((((t * ((y t) ^ 2)) + (sin (π * (y t)))) - (2 * (t ^ 2))) - 10))
      (((((1 * ((y x) ^ 2) + x * (2 * (y x)^1 * m)) + (cos (π * (y x)) * (0 * (y x) + π * m))) - (0 * (x ^ 2) + 2 * (2 * x^1 * 1))) - 0)) x := by
    convert (((((hasDerivAt_id' x).mul (hy.pow 2)).add (((hasDerivAt_const x (π : ℝ)).mul hy).sin)).sub ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).sub (hasDerivAt_const x (10 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise314 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : (y x) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, ((((t / (y t)) + (5 * t)) - 7) + ((3 * (y t)) / 4)) = 0) :
    (y x-x*m)/y x^2+5+3*m/4 = 0 := by
  have h : HasDerivAt (fun t : ℝ => ((((t / (y t)) + (5 * t)) - 7) + ((3 * (y t)) / 4)))
      ((((((1 * (y x) - x * m) / (y x)^2) + (0 * x + 5 * 1)) - 0) + (((0 * (y x) + 3 * m) * 4 - (3 * (y x)) * 0) / 4^2))) x := by
    convert (((((hasDerivAt_id' x).div hy h1).add ((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x))).sub (hasDerivAt_const x (7 : ℝ))).add (((hasDerivAt_const x (3 : ℝ)).mul hy).div (hasDerivAt_const x (4 : ℝ)) (by norm_num))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise315 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t * (y t)) + (sin t)) - 1) = 0) :
    y x+x*m+cos x = 0 := by
  have h : HasDerivAt (fun t : ℝ => (((t * (y t)) + (sin t)) - 1))
      ((((1 * (y x) + x * m) + (cos x * 1)) - 0)) x := by
    convert ((((hasDerivAt_id' x).mul hy).add ((hasDerivAt_id' x).sin)).sub (hasDerivAt_const x (1 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise316 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((2 * (t ^ 3)) + (2 * ((y t) ^ 3))) - ((9 * t) * (y t))) = 0) :
    (6*y x^2-9*x)*m = 9*y x-6*x^2 := by
  have h : HasDerivAt (fun t : ℝ => (((2 * (t ^ 3)) + (2 * ((y t) ^ 3))) - ((9 * t) * (y t))))
      ((((0 * (x ^ 3) + 2 * (3 * x^2 * 1)) + (0 * ((y x) ^ 3) + 2 * (3 * (y x)^2 * m))) - ((0 * x + 9 * 1) * (y x) + (9 * x) * m))) x := by
    convert ((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).add ((hasDerivAt_const x (2 : ℝ)).mul (hy.pow 3))).sub (((hasDerivAt_const x (9 : ℝ)).mul (hasDerivAt_id' x)).mul hy)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise317 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t ^ 2) + ((2 * t) * (y t))) - (3 * ((y t) ^ 2))) = 0) :
    (x-3*y x)*m = -x-y x := by
  have h : HasDerivAt (fun t : ℝ => (((t ^ 2) + ((2 * t) * (y t))) - (3 * ((y t) ^ 2))))
      ((((2 * x^1 * 1) + ((0 * x + 2 * 1) * (y x) + (2 * x) * m)) - (0 * ((y x) ^ 2) + 3 * (2 * (y x)^1 * m)))) x := by
    convert ((((hasDerivAt_id' x).pow 2).add (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).mul hy)).sub ((hasDerivAt_const x (3 : ℝ)).mul (hy.pow 2))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise318 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((((y t) ^ 3) - (27 * (y t))) - (t ^ 2)) + 90) = 0) :
    (3*y x^2-27)*m = 2*x := by
  have h : HasDerivAt (fun t : ℝ => (((((y t) ^ 3) - (27 * (y t))) - (t ^ 2)) + 90))
      (((((3 * (y x)^2 * m) - (0 * (y x) + 27 * m)) - (2 * x^1 * 1)) + 0)) x := by
    convert ((((hy.pow 3).sub ((hasDerivAt_const x (27 : ℝ)).mul hy)).sub ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (90 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise319 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 2) + (t * (y t))) + ((y t) ^ 2)) - 7) = 0) :
    (x+2*y x)*m = -2*x-y x := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 2) + (t * (y t))) + ((y t) ^ 2)) - 7))
      (((((2 * x^1 * 1) + (1 * (y x) + x * m)) + (2 * (y x)^1 * m)) - 0)) x := by
    convert (((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).mul hy)).add (hy.pow 2)).sub (hasDerivAt_const x (7 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise320 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : x ≠ -1) (h2 : x ≠ 1) (h3 : (y x) ≠ -1) (h4 : (y x) ≠ 1)
    (curve : ∀ᶠ t in 𝓝 x, (((arcsin t) + (arcsin (y t))) - (π / 6)) = 0) :
    1/√(1-x^2)+1/√(1-y x^2)*m = 0 := by
  have h : HasDerivAt (fun t : ℝ => (((arcsin t) + (arcsin (y t))) - (π / 6)))
      ((((1/√(1-x^2) * 1) + (1/√(1-(y x)^2) * m)) - ((0 * 6 - π * 0) / 6^2))) x := by
    convert ((((Real.hasDerivAt_arcsin (x := x) h1 h2).comp x (hasDerivAt_id' x)).add ((Real.hasDerivAt_arcsin (x := (y x)) h3 h4).comp x hy)).sub ((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (6 : ℝ)) (by norm_num))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise321 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((arctan (t + (y t))) - (t ^ 2)) - (π / 4)) = 0) :
    1/(1+(x+y x)^2)*(1+m) = 2*x := by
  have h : HasDerivAt (fun t : ℝ => (((arctan (t + (y t))) - (t ^ 2)) - (π / 4)))
      ((((1/(1+(x + (y x))^2) * (1 + m)) - (2 * x^1 * 1)) - ((0 * 4 - π * 0) / 4^2))) x := by
    convert (((((hasDerivAt_id' x).add hy).arctan).sub ((hasDerivAt_id' x).pow 2)).sub ((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (4 : ℝ)) (by norm_num))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise322 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 2) + ((6 * t) * (y t))) - (2 * ((y t) ^ 2))) - 3) = 0) :
    (3*x-2*y x)*m = -x-3*y x := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 2) + ((6 * t) * (y t))) - (2 * ((y t) ^ 2))) - 3))
      (((((2 * x^1 * 1) + ((0 * x + 6 * 1) * (y x) + (6 * x) * m)) - (0 * ((y x) ^ 2) + 2 * (2 * (y x)^1 * m))) - 0)) x := by
    convert (((((hasDerivAt_id' x).pow 2).add (((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_id' x)).mul hy)).sub ((hasDerivAt_const x (2 : ℝ)).mul (hy.pow 2))).sub (hasDerivAt_const x (3 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise323 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t ^ 3) * (y t)) - ((81 ^ 3) * 16)) = 0) :
    x^3*m = -3*x^2*y x := by
  have h : HasDerivAt (fun t : ℝ => (((t ^ 3) * (y t)) - ((81 ^ 3) * 16)))
      ((((3 * x^2 * 1) * (y x) + (x ^ 3) * m) - ((3 * 81^2 * 0) * 16 + (81 ^ 3) * 0))) x := by
    convert ((((hasDerivAt_id' x).pow 3).mul hy).sub (((hasDerivAt_const x (81 : ℝ)).pow 3).mul (hasDerivAt_const x (16 : ℝ)))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise324 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((t * ((y t) ^ 2)) - (27 * (8 ^ 2))) = 0) :
    2*x*y x*m = -y x^2 := by
  have h : HasDerivAt (fun t : ℝ => ((t * ((y t) ^ 2)) - (27 * (8 ^ 2))))
      (((1 * ((y x) ^ 2) + x * (2 * (y x)^1 * m)) - (0 * (8 ^ 2) + 27 * (2 * 8^1 * 0)))) x := by
    convert (((hasDerivAt_id' x).mul (hy.pow 2)).sub ((hasDerivAt_const x (27 : ℝ)).mul ((hasDerivAt_const x (8 : ℝ)).pow 2))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise325 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((t ^ 2) * (y t)) - 255) = 0) :
    x^2*m = -2*x*y x := by
  have h : HasDerivAt (fun t : ℝ => (((t ^ 2) * (y t)) - 255))
      ((((2 * x^1 * 1) * (y x) + (x ^ 2) * m) - 0)) x := by
    convert ((((hasDerivAt_id' x).pow 2).mul hy).sub (hasDerivAt_const x (255 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise327 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, (((2 * (t ^ 2)) + ((4 * t) * (y t))) - 78) = 0) :
    x*m = -x-y x := by
  have h : HasDerivAt (fun t : ℝ => (((2 * (t ^ 2)) + ((4 * t) * (y t))) - 78))
      ((((0 * (x ^ 2) + 2 * (2 * x^1 * 1)) + ((0 * x + 4 * 1) * (y x) + (4 * x) * m)) - 0)) x := by
    convert ((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x)).mul hy)).sub (hasDerivAt_const x (78 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise328 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((sin (y t)) - t) = 0) :
    cos (y x)*m = 1 := by
  have h : HasDerivAt (fun t : ℝ => ((sin (y t)) - t))
      (((cos (y x) * m) - 1)) x := by
    convert ((hy.sin).sub (hasDerivAt_id' x)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  try simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise329 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x)
    (curve : ∀ᶠ t in 𝓝 x, ((cos (y t)) - t) = 0) :
    -sin (y x)*m = 1 := by
  have h : HasDerivAt (fun t : ℝ => ((cos (y t)) - t))
      (((-sin (y x) * m) - 1)) x := by
    convert ((hy.cos).sub (hasDerivAt_id' x)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  try simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]

theorem exercise330 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : cos (y x) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, ((tan (y t)) - t) = 0) :
    (1/cos (y x)^2)*m = 1 := by
  have h : HasDerivAt (fun t : ℝ => ((tan (y t)) - t))
      (((1/(cos (y x))^2 * m) - 1)) x := by
    convert (((Real.hasDerivAt_tan (x := (y x)) h1).comp x hy).sub (hasDerivAt_id' x)) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  try simp only [one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add,pow_one] at e
  linarith only [e]


/-- A line is represented by its ordinate at the argument t. -/
def line (a b m t : ℝ) := b+m*(t-a)

theorem example70 (y : ℝ → ℝ) (x m n : ℝ) (hy : HasDerivAt y m x)
    (hd : HasDerivAt (deriv y) n x) (h : ∀ᶠ t in 𝓝 x, t+y t*deriv y t = 0)
    (hc : x^2+y x^2 = 25) (hp : y x ≠ 0) : n = -25/y x^3 := by
  have e := implicitZero ((hasDerivAt_id' x).add (hy.mul hd)) h
  have a : x+y x*m = 0 := by simpa [hy.deriv] using h.self_of_nhds
  rw [hy.deriv] at e
  rw [eq_div_iff (pow_ne_zero 3 hp)]
  have q : x^2 = (y x*m)^2 := by nlinarith [congrArg (fun z : ℝ => z^2) (show x = -(y x*m) by linarith)]
  nlinarith only [hc,q,congrArg (fun v : ℝ => v*y x^2) e]

theorem example71 (m t : ℝ) (e : 3+(-4)*m = 0) :
    m = 3/4 ∧ line 3 (-4) m t = 3/4*t-25/4 := by
  have hm : m = 3/4 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem example72Line (m t : ℝ) (e : (3*(3/2)^2-3*(3/2))*m = 3*(3/2)-3*(3/2)^2) :
    m = -1 ∧ line (3/2) ((3/2)) m t = 3-t := by
  have hm : m = -1 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem example73Line (m t : ℝ) (e : 4*3+8*m = 0) :
    m = -3/2 ∧ line 3 (8) m t = -3/2*t+25/2 := by
  have hm : m = -3/2 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem checkpoint49 (m t : ℝ) (e : 3*m=5) :
    m = 5/3 ∧ line 5 (3) m t = 5/3*t-16/3 := by
  have hm : m = 5/3 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise310Line (m t : ℝ) (e : 4*m = -5) :
    m = -5/4 ∧ line (-1) ((-1)) m t = -5/4*t-9/4 := by
  have hm : m = -5/4 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise311Line (m t : ℝ) (e : 18*m = -9) :
    m = -1/2 ∧ line 2 (1) m t = 2-t/2 := by
  have hm : m = -1/2 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise314Line (m t : ℝ) (e : (2-m)/4+5+3*m/4=0) :
    m = -11 ∧ line 1 (2) m t = 13-11*t := by
  have hm : m = -11 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise316Line (m t : ℝ) (e : -12*m = -15) :
    m = 5/4 ∧ line 2 (1) m t = 5/4*t-3/2 := by
  have hm : m = 5/4 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise317Line (m t : ℝ) (e : -2*m = -2) :
    m = 1 ∧ line 1 (1) m t = t := by
  have hm : m = 1 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise321Line (m t : ℝ) (e : (1+m)/2=0) :
    m = -1 ∧ line 0 (1) m t = 1-t := by
  have hm : m = -1 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise323Rate (m t : ℝ) (e : 81^3*m = -3*81^2*16) :
    m = -16/27 ∧ line 81 (16) m t = 64-16/27*t := by
  have hm : m = -16/27 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise324Rate (m t : ℝ) (e : 2*27*8*m = -8^2) :
    m = -4/27 ∧ line 27 (8) m t = 12-4/27*t := by
  have hm : m = -4/27 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem exercise327Rate (m t : ℝ) (e : 3*m = -3-5) :
    m = -8/3 ∧ line 3 (5) m t = 13-8/3*t := by
  have hm : m = -8/3 := by linarith
  exact ⟨hm, by rw [hm, line]; ring⟩

theorem example73Intercept : line 3 8 (-3/2) (25/3) = 0 := by norm_num [line]

theorem exercise312Line (m : ℝ) (e : 2*(1+π/4*m) = m) : m = 4/(2-π) := by
  rw [eq_div_iff (by linarith [Real.pi_gt_three] : 2-π ≠ 0)]
  linarith

theorem exercise313Line (m : ℝ) (e : (-12-π)*m = -1) : m = 1/(12+π) := by
  rw [eq_div_iff (by positivity : 12+π ≠ 0)]
  linarith

theorem exercise315Line (m : ℝ) (e : π/2*m+cos (π/2) = 0) : m = 0 := by
  rw [Real.cos_pi_div_two,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left Real.pi_div_two_pos.ne'

theorem exercise316Normal (t : ℝ) :
    (5/4:ℝ)*(-4/5) = -1 ∧ line 2 1 (-4/5) t = 13/5-4/5*t := by
  unfold line
  constructor <;> ring

theorem exercise317Intersection (x y : ℝ) (normal : y = 2-x) :
    x^2+2*x*y-3*y^2 = 0 ↔ (x=1 ∧ y=1) ∨ (x=3 ∧ y = -1) := by
  subst y
  rw [show x^2+2*x*(2-x)-3*(2-x)^2 = -4*(x-1)*(x-3) by ring]
  simp only [mul_eq_zero,sub_eq_zero]
  constructor <;> intro h <;> rcases h with (h|h) <;> grind

theorem exercise318Vertical (x y : ℝ) (curve : y^3-27*y = x^2-90) :
    3*y^2-27 = 0 ↔ (y=3 ∧ (x=6 ∨ x= -6)) ∨ (y= -3 ∧ (x=12 ∨ x= -12)) := by
  constructor
  · intro h
    have e : (y-3)*(y+3)=0 := by linarith
    rcases mul_eq_zero.mp e with l|l
    · have a : y = 3 := by linarith
      rw [a] at curve
      have b : (x-6)*(x+6)=0 := by linarith
      exact Or.inl ⟨a,by rcases mul_eq_zero.mp b with u|u <;> [left;right] <;> linarith⟩
    · have a : y = -3 := by linarith
      rw [a] at curve
      have b : (x-12)*(x+12)=0 := by linarith
      exact Or.inr ⟨a,by rcases mul_eq_zero.mp b with u|u <;> [left;right] <;> linarith⟩
  · rintro (⟨rfl,_⟩|⟨rfl,_⟩) <;> norm_num

theorem exercise319Intercepts (x m : ℝ) (h : x^2=7) (e : x*m = -2*x) :
    (x=√7 ∨ x= -√7) ∧ m= -2 := by
  have z : (x-√7)*(x+√7)=0 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hx : x ≠ 0 := by intro a; norm_num [a] at h
  exact ⟨by rcases mul_eq_zero.mp z with u|u <;> [left;right] <;> linarith,
    mul_left_cancel₀ hx (by linarith)⟩

theorem exercise320Line (m : ℝ) (e : 1+1/√(1-(1/2:ℝ)^2)*m = 0) :
    m = -√(1-(1/2:ℝ)^2) := by
  have h : √(1-(1/2:ℝ)^2) ≠ 0 := by positivity
  field_simp at e
  linarith

theorem exercise322Second (y : ℝ → ℝ) (x m n : ℝ) (hy : HasDerivAt y m x)
    (hd : HasDerivAt (deriv y) n x)
    (h : ∀ᶠ t in 𝓝 x, (3*t-2*y t)*deriv y t + t+3*y t = 0) :
    (3*x-2*y x)*n = 2*m^2-6*m-1 := by
  have i := hasDerivAt_id' x
  have e := implicitZero (((((i.const_mul 3).sub (hy.const_mul 2)).mul hd).add i).add (hy.const_mul 3)) h
  rw [hy.deriv] at e
  change (3*1-2*m)*m + (3*x-2*y x)*n+1+3*m = 0 at e
  linarith

theorem exercise325Data :
    (1/3:ℝ)*π*4^2*16 ≠ 85*π ∧ (1/3:ℝ)*π*4^2*16 = 256*π/3 ∧
    (∀ m : ℝ, 4^2*m = -2*4*16 → m = -8) := by
  exact ⟨by linarith [Real.pi_pos],by ring,by intro m h; linarith⟩

theorem exercise326 (x y : ℝ) : x*x+x*x+4*(x*y) = 2*x^2+4*x*y := by ring


/-! Specialization of the implicit slope relations at points of contact. -/

theorem exercise310Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (-1))
    (point : y (-1) = -1) (curve : ∀ᶠ t in 𝓝 (-1:ℝ), t^4*y t-t*y t^3+2 = 0) :
    m = -5/4 := by
  have e := exercise310 y (-1) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise311Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (2))
    (point : y (2) = 1) (curve : ∀ᶠ t in 𝓝 (2:ℝ), t^2*y t^2+5*t*y t-14 = 0) :
    m = -1/2 := by
  have e := exercise311 y (2) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise314Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (1))
    (point : y (1) = 2) (curve : ∀ᶠ t in 𝓝 (1:ℝ), t/y t+5*t-7+3*y t/4 = 0) :
    m = -11 := by
  have e := exercise314 y (1) m hy (by rw [point]; norm_num) curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise316Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (2))
    (point : y (2) = 1) (curve : ∀ᶠ t in 𝓝 (2:ℝ), 2*t^3+2*y t^3-9*t*y t = 0) :
    m = 5/4 := by
  have e := exercise316 y (2) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise317Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (1))
    (point : y (1) = 1) (curve : ∀ᶠ t in 𝓝 (1:ℝ), t^2+2*t*y t-3*y t^2 = 0) :
    m = 1 := by
  have e := exercise317 y (1) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise321Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (0))
    (point : y (0) = 1) (curve : ∀ᶠ t in 𝓝 (0:ℝ), arctan (t+y t)-t^2-π/4 = 0) :
    m = -1 := by
  have e := exercise321 y (0) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise323Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (81))
    (point : y (81) = 16) (curve : ∀ᶠ t in 𝓝 (81:ℝ), t^3*y t-81^3*16 = 0) :
    m = -16/27 := by
  have e := exercise323 y (81) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise324Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (27))
    (point : y (27) = 8) (curve : ∀ᶠ t in 𝓝 (27:ℝ), t*y t^2-27*8^2 = 0) :
    m = -4/27 := by
  have e := exercise324 y (27) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise327Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (3))
    (point : y (3) = 5) (curve : ∀ᶠ t in 𝓝 (3:ℝ), 2*t^2+4*t*y t-78 = 0) :
    m = -8/3 := by
  have e := exercise327 y (3) m hy curve
  rw [point] at e
  norm_num at e
  <;> linarith

theorem exercise312Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (π/4))
    (point : y (π/4) = 1) (curve : ∀ᶠ t in 𝓝 (π/4), tan (t*y t)-y t = 0) :
    m = 4/(2-π) := by
  have s : cos (π/4)^2 = 1/2 := by
    rw [Real.cos_pi_div_four,div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have e := exercise312 y (π/4) m hy (by rw [point,mul_one]; intro h; rw [h] at s; norm_num at s) curve
  rw [point,mul_one,s] at e
  apply exercise312Line
  convert e using 1 <;> norm_num

theorem exercise313Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m 2)
    (point : y 2 = -3) (curve : ∀ᶠ t in 𝓝 (2:ℝ), t*y t^2+sin (π*y t)-2*t^2-10 = 0) :
    m = 1/(12+π) := by
  have e := exercise313 y 2 m hy curve
  rw [point, show π*(-3) = -(π+2*π) by ring,Real.cos_neg,Real.cos_add_two_pi,Real.cos_pi] at e
  apply exercise313Line
  linarith

theorem exercise315Contact (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m (π/2))
    (point : y (π/2) = 0) (curve : ∀ᶠ t in 𝓝 (π/2), t*y t+sin t-1 = 0) :
    m = 0 := by
  have e := exercise315 y (π/2) m hy curve
  rw [point,zero_add] at e
  exact exercise315Line m e

theorem exercise323Production (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (production : 60*x^((3:ℝ)/4)*y^((1:ℝ)/4) = 3240) : x^3*y = 81^3*16 := by
  have h := congrArg (fun z : ℝ => z^4) production
  dsimp only at h
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hy.le] at h
  rw [show (3:ℝ)/4*(↑(4:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  norm_num at h
  linarith

theorem exercise324Production (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (production : 30*x^((1:ℝ)/3)*y^((2:ℝ)/3) = 360) : x*y^2 = 27*8^2 := by
  have h := congrArg (fun z : ℝ => z^3) production
  dsimp only at h
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hy.le] at h
  rw [show (2:ℝ)/3*(↑(3:ℕ):ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  norm_num at h
  linarith

theorem exercise325Compatible (y : ℝ → ℝ) (m : ℝ) (hy : HasDerivAt y m 4)
    (point : y 4 = 16) (curve : ∀ᶠ t in 𝓝 (4:ℝ), t^2*y t = 256) : m = -8 := by
  have h := implicitZero ((((hasDerivAt_id' (4:ℝ)).pow 2).mul hy).sub_const 256)
    (by filter_upwards [curve] with t ht; exact sub_eq_zero.mpr ht)
  change 2*(4:ℝ)^(2-1:ℕ)*1*y 4+4^2*m = 0 at h
  rw [point] at h
  norm_num at h
  <;> linarith

end PhysicsDegree.Derivatives.Implicit
end
