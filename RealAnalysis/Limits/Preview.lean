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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Limits.Preview

def secant (f : ℝ → ℝ) (a x : ℝ) := (f x - f a) / (x - a)

def rate (f : ℝ → ℝ) (a m : ℝ) := Tendsto (secant f a) (𝓝[≠] a) (𝓝 m)

theorem rateOfDerivative {f : ℝ → ℝ} {a m : ℝ} (h : HasDerivAt f m a) : rate f a m := by
  have t := h.tendsto_slope
  rw [slope_fun_def_field] at t
  exact t

def tangent (f : ℝ → ℝ) (a m x : ℝ) := f a + m * (x - a)

theorem example1 :
    secant (fun x => x^2) 1 2 = 3 ∧ secant (fun x => x^2) 1 (3/2) = 5/2 ∧
    rate (fun x => x^2) 1 2 := by
  refine ⟨by norm_num [secant], by norm_num [secant], rateOfDerivative ?_⟩
  convert (hasDerivAt_id' (1:ℝ)).pow 2 using 1 <;> first | rfl | norm_num

theorem checkpoint1 : secant (fun x => x^2) 1 (5/4) = 9/4 := by norm_num [secant]

def rock (t : ℝ) := -16*t^2+64

theorem example2 : secant rock 0.49 0.5 = -15.84 ∧ secant rock 0.5 0.51 = -16.16 ∧
    rate rock 0.5 (-16) := by
  refine ⟨by norm_num [secant, rock], by norm_num [secant, rock], rateOfDerivative ?_⟩
  convert (((hasDerivAt_id' (0.5:ℝ)).pow 2).const_mul (-16)).add_const 64 using 1 <;> first | rfl | norm_num

theorem checkpoint2 : secant (fun t => t^3) 2 2.001 = 12.006001 ∧
    rate (fun t => t^3) 2 12 := by
  refine ⟨by norm_num [secant], rateOfDerivative ?_⟩
  convert (hasDerivAt_id' (2:ℝ)).pow 3 using 1 <;> first | rfl | norm_num

def parabola (x : ℝ) := x^2+1

theorem example3 : parabola 0 + parabola 1 + parabola 2 = 8 := by norm_num [parabola]
theorem checkpoint3 : parabola 1 + parabola 2 + parabola 3 = 17 := by norm_num [parabola]

def row (f : ℝ → ℝ) (a x y m : ℝ) := f x = y ∧ secant f a x = m

theorem exercise1 :
    row parabola 1 1.1 2.21 2.1 ∧ row parabola 1 1.01 2.0201 2.01 ∧
    row parabola 1 1.001 2.002001 2.001 ∧ row parabola 1 1.0001 2.00020001 2.0001 := by
  norm_num [row, secant, parabola]

theorem exercise2 : rate parabola 1 2 := by
  apply rateOfDerivative
  convert ((hasDerivAt_id' (1:ℝ)).pow 2).add_const 1 using 1 <;> first | rfl | norm_num

theorem exercise3 (x : ℝ) : tangent parabola 1 2 x = 2*x ∧ parabola x - 2*x = (x-1)^2 := by
  unfold tangent parabola
  constructor <;> ring

def cube (x : ℝ) := x^3

theorem exercise4 : row cube 1 1.1 1.331 3.31 ∧ row cube 1 1.01 1.030301 3.0301 ∧
    row cube 1 1.001 1.003003001 3.003001 ∧
    row cube 1 1.0001 1.000300030001 3.00030001 := by norm_num [row, secant, cube]

theorem exercise5 : rate cube 1 3 := by
  apply rateOfDerivative
  convert (hasDerivAt_id' (1:ℝ)).pow 3 using 1 <;> first | rfl | norm_num

theorem exercise6 (x : ℝ) : tangent cube 1 3 x = 3*x-2 ∧ cube x - (3*x-2) = (x-1)^2*(x+2) := by
  unfold tangent cube
  constructor <;> ring

theorem rootFour : √(4:ℝ) = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem rootRow (x : ℝ) (h : 4 < x) : row Real.sqrt 4 x (√x) (1/(√x+2)) := by
  refine ⟨rfl, ?_⟩
  unfold secant
  rw [rootFour, div_eq_div_iff (by linarith : x-4 ≠ 0) (by positivity : √x+2 ≠ 0)]
  nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]

theorem exercise7 :
    row Real.sqrt 4 4.1 (√(4.1:ℝ)) (1/(√(4.1:ℝ)+2)) ∧
    row Real.sqrt 4 4.01 (√(4.01:ℝ)) (1/(√(4.01:ℝ)+2)) ∧
    row Real.sqrt 4 4.001 (√(4.001:ℝ)) (1/(√(4.001:ℝ)+2)) ∧
    row Real.sqrt 4 4.0001 (√(4.0001:ℝ)) (1/(√(4.0001:ℝ)+2)) := by
  exact ⟨rootRow _ (by norm_num), rootRow _ (by norm_num), rootRow _ (by norm_num),
    rootRow _ (by norm_num)⟩

theorem exercise8 : rate Real.sqrt 4 (1/4) := by
  apply rateOfDerivative
  convert Real.hasDerivAt_sqrt (show (4:ℝ) ≠ 0 by norm_num) using 1
  norm_num [rootFour]

theorem exercise9 (x : ℝ) : tangent Real.sqrt 4 (1/4) x = x/4+1 := by
  unfold tangent
  rw [rootFour]
  ring

def wave (x : ℝ) := Real.cos (π*x)

theorem phase : wave 1.5 = 0 ∧ Real.sin (π*1.5) = -1 := by
  unfold wave
  rw [show π*1.5 = π + π/2 by ring, Real.cos_add, Real.sin_add]
  simp

theorem exercise10 :
    row wave 1.5 1.4 (Real.cos (π*1.4)) (-10*Real.cos (π*1.4)) ∧
    row wave 1.5 1.49 (Real.cos (π*1.49)) (-100*Real.cos (π*1.49)) ∧
    row wave 1.5 1.499 (Real.cos (π*1.499)) (-1000*Real.cos (π*1.499)) ∧
    row wave 1.5 1.4999 (Real.cos (π*1.4999)) (-10000*Real.cos (π*1.4999)) := by
  unfold row secant
  rw [phase.1]
  unfold wave
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> ring

theorem exercise11 : rate wave 1.5 π := by
  apply rateOfDerivative
  convert ((hasDerivAt_id' (1.5:ℝ)).const_mul π).cos using 1
  · rfl
  rw [phase.2]
  ring

theorem exercise12 (x : ℝ) : tangent wave 1.5 π x = π*(x-1.5) := by
  simp [tangent, phase.1]

def reciprocal (x : ℝ) := 1/x

theorem exercise13 :
    row reciprocal (-1) (-1.05) (-20/21) (-20/21) ∧
    row reciprocal (-1) (-1.01) (-100/101) (-100/101) ∧
    row reciprocal (-1) (-1.005) (-200/201) (-200/201) ∧
    row reciprocal (-1) (-1.001) (-1000/1001) (-1000/1001) := by
  norm_num [row, secant, reciprocal]

theorem exercise14 : rate reciprocal (-1) (-1) := by
  apply rateOfDerivative
  convert (hasDerivAt_const (-1:ℝ) (1:ℝ)).div (hasDerivAt_id' (-1:ℝ)) (by norm_num) using 1 <;> first | rfl | norm_num

theorem exercise15 (x : ℝ) : tangent reciprocal (-1) (-1) x = -x-2 := by
  unfold tangent reciprocal
  ring

def ball (t : ℝ) := 200 - 4.9*t^2
def stone (t : ℝ) := 15*t - 4.9*t^2
def rocket (t : ℝ) := 600 + 78.4*t - 4.9*t^2
def runner (t : ℝ) := t^3/6 + 4*t

theorem exercise16 :
    secant ball 4.99 5 = -48.951 ∧
    secant ball 5 5.01 = -49.049 ∧
    secant ball 4.999 5 = -48.9951 ∧
    secant ball 5 5.001 = -49.0049 := by
  norm_num [secant, ball]

theorem exercise17 : rate ball 5 (-49) := by
  have h := hasDerivAt_id' (5:ℝ)
  apply rateOfDerivative
  convert (hasDerivAt_const (5:ℝ) (200:ℝ)).sub ((h.pow 2).const_mul 4.9) using 1 <;> first | rfl | norm_num

theorem exercise18 :
    secant stone 1 1.05 = 4.955 ∧
    secant stone 1 1.01 = 5.151 ∧
    secant stone 1 1.005 = 5.1755 ∧
    secant stone 1 1.001 = 5.1951 := by
  norm_num [secant, stone]

theorem exercise19 : rate stone 1 (5.2) := by
  have h := hasDerivAt_id' (1:ℝ)
  apply rateOfDerivative
  convert (h.const_mul 15).sub ((h.pow 2).const_mul 4.9) using 1 <;> first | rfl | norm_num

theorem exercise20 :
    secant rocket 9 9.01 = -9.849 ∧
    secant rocket 8.99 9 = -9.751 ∧
    secant rocket 9 9.001 = -9.8049 ∧
    secant rocket 8.999 9 = -9.7951 := by
  norm_num [secant, rocket]

theorem exercise21 : rate rocket 9 (-9.8) := by
  have h := hasDerivAt_id' (9:ℝ)
  apply rateOfDerivative
  convert ((h.const_mul 78.4).const_add 600).sub ((h.pow 2).const_mul 4.9) using 1 <;> first | rfl | norm_num

theorem exercise22 :
    secant runner 1.95 2.05 = 6+1/2400 ∧
    secant runner 1.995 2.005 = 6+1/240000 ∧
    secant runner 1.9995 2.0005 = 6+1/24000000 ∧
    secant runner 2 2.00001 = 6+1/100000+1/60000000000 := by
  norm_num [secant, runner]

theorem exercise23 : rate runner 2 (6) := by
  have h := hasDerivAt_id' (2:ℝ)
  apply rateOfDerivative
  convert ((h.pow 3).div_const 6).add (h.const_mul 4) using 1 <;> first | rfl | norm_num

theorem exercise24 (x y : ℝ) :
    (x ∈ Set.Icc (-1:ℝ) 2 ∧ 0 ≤ y ∧ y ≤ |x|) ↔
    (x ∈ Set.Icc (-1:ℝ) 0 ∧ 0 ≤ y ∧ y ≤ -x) ∨ (x ∈ Set.Icc (0:ℝ) 2 ∧ 0 ≤ y ∧ y ≤ x) := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]
    simp only [Set.mem_Icc]
    grind
  · rw [abs_of_nonneg h]
    simp only [Set.mem_Icc]
    grind

theorem exercise25 :
    (∫ x in (-1:ℝ)..2, |x|) = 5/2 ∧ (0+0+1:ℝ) < 5/2 ∧ (5/2:ℝ) < 1+1+2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |x|) MeasureTheory.volume a b :=
    fun a b => continuous_id.abs.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (h (-1:ℝ) 0) (h 0 2)]
  have l : (∫ x in (-1:ℝ)..0, |x|) = ∫ x in (-1:ℝ)..0, -x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    exact abs_of_nonpos hx.2
  have r : (∫ x in (0:ℝ)..2, |x|) = ∫ x in (0:ℝ)..2, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
    exact abs_of_nonneg hx.1
  rw [l, r, intervalIntegral.integral_neg, integral_id, integral_id]
  norm_num

theorem exercise26 (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    y = √(1-x^2) ↔ 0 ≤ y ∧ x^2+y^2 = 1 := by
  have h : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  constructor
  · rintro rfl
    exact ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt h]; ring⟩
  · rintro ⟨hy, he⟩
    rw [show 1-x^2 = y^2 by linarith, Real.sqrt_sq hy]

theorem exercise27 : (∫ x in (-1:ℝ)..1, √(1-x^2)) = π/2 ∧
    (0+2+2+2+0)*0.4^2 < π/2 ∧ π/2 < (2+3+3+3+2)*0.4^2 := by
  exact ⟨integral_sqrt_one_sub_sq, by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩

theorem exercise28 (x : ℝ) : 0 ≤ -x^2+1 ↔ x ∈ Set.Icc (-1:ℝ) 1 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]
  · rintro ⟨l,r⟩
    nlinarith

theorem exercise29 : (∫ x in (-1:ℝ)..1, -x^2+1) = 4/3 ∧ |(4/3:ℝ)-1.333| < 0.001 := by
  refine ⟨?_, by norm_num⟩
  simp_rw [show ∀ x : ℝ, -x^2+1 = 1-x^2 by intro x; ring]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => x^2) intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  norm_num

end PhysicsDegree.Limits.Preview
end
