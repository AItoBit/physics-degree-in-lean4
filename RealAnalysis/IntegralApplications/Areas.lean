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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.IntegralApplications.Areas

/-! ### 6.1 Areas between curves
Coordinates can denote either horizontal or vertical slices. Each integral
uses the width of one slice. For crossings we list the individual pieces.
-/

open MeasureTheory

def between (f g : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, |f x-g x|

theorem law1 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, g x ≤ f x) :
    between f g a b = ∫ x in a..b, f x - g x := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun x hx => abs_of_nonneg (sub_nonneg.mpr (h x hx))

theorem law2 {f g : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ x ∈ Set.Icc a c, g x ≤ f x) (hr : ∀ x ∈ Set.Icc c b, f x ≤ g x) :
    between f g a b = (∫ x in a..c, f x-g x) + (∫ x in c..b, g x-f x) := by
  have hc : Continuous (fun x => |f x-g x|) := (hf.sub hg).abs
  have e : between f g c b = between g f c b := by
    unfold between
    apply intervalIntegral.integral_congr
    intro x _
    exact abs_sub_comm (f x) (g x)
  calc
    _ = between f g a c + between f g c b :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable a c) (hc.intervalIntegrable c b)).symm
    _ = _ := by rw [law1 hac hl,e,law1 hcb hr]

theorem law3 {u v : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ y ∈ Set.Icc c d, v y ≤ u y) :
    between u v c d = (∫ y in c..d, u y) - (∫ y in c..d, v y) := by
  rw [law1 hcd h,intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]

/-- Evaluates polynomial sections without decimal quadrature. -/
theorem quarticIntegral (f : ℝ → ℝ) (a b c d e l r : ℝ)
    (h : ∀ x, f x = a*x^4+b*x^3+c*x^2+d*x+e) :
    (∫ x in l..r, f x) = a*(r^5-l^5)/5+b*(r^4-l^4)/4+c*(r^3-l^3)/3+d*(r^2-l^2)/2+e*(r-l) := by
  simp_rw [h]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,integral_pow,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  · norm_num <;> ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem difference (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ x in a..b, f x-g x) = (∫ x in a..b, f x)-(∫ x in a..b, g x) :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem powerUnit (p : ℝ) (hp : 0 ≤ p) : (∫ x in (0:ℝ)..1, x^p) = 1/(p+1) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),Real.one_rpow,sub_zero]

theorem rootUnit : (∫ x in (0:ℝ)..1, Real.sqrt x) = 2/3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [powerUnit _ (by norm_num)]
  norm_num

theorem trigGap (a b : ℝ) :
    (∫ x in a..b, Real.sin x-Real.cos x) =
    Real.cos a-Real.cos b-(Real.sin b-Real.sin a) := by
  rw [difference _ _ Real.continuous_sin Real.continuous_cos,integral_sin,integral_cos]

theorem reverseTrigGap (a b : ℝ) :
    (∫ x in a..b, Real.cos x-Real.sin x) =
    Real.sin b-Real.sin a-(Real.cos a-Real.cos b) := by
  rw [difference _ _ Real.continuous_cos Real.continuous_sin,integral_sin,integral_cos]

theorem example1 : (∫ x in (1:ℝ)..(4), (x+4)-(3-x/2)) = 57/4 := by
  rw [quarticIntegral (fun x => (x+4)-(3-x/2)) 0 0 0 (3/2) 1 (1) (4) (by intro x; ring)]
  norm_num <;> ring

theorem checkpoint1 : (∫ x in (1:ℝ)..(5), (x/2+5)-(x+1/2)) = 12 := by
  rw [quarticIntegral (fun x => (x/2+5)-(x+1/2)) 0 0 0 (-1/2) (9/2) (1) (5) (by intro x; ring)]
  norm_num <;> ring

theorem example2 : (∫ x in (-2:ℝ)..(6), 9-(x/2)^2-(6-x)) = 64/3 := by
  rw [quarticIntegral (fun x => 9-(x/2)^2-(6-x)) 0 0 (-1/4) 1 3 (-2) (6) (by intro x; ring)]
  norm_num <;> ring

theorem checkpoint2 : (∫ x in (0:ℝ)..(1), x-x^4) = 3/10 := by
  rw [quarticIntegral (fun x => x-x^4) (-1) 0 0 1 0 (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem example3 : (∫ x in (0:ℝ)..π/4, Real.cos x-Real.sin x) + (∫ x in π/4..π, Real.sin x-Real.cos x) = 2*Real.sqrt 2 := by
  rw [reverseTrigGap,trigGap,Real.cos_zero,Real.sin_zero,Real.cos_pi,Real.sin_pi,Real.sin_pi_div_four,Real.cos_pi_div_four]
  ring

theorem checkpoint3 : (∫ x in π/2..(π/4+π), Real.sin x-Real.cos x) + (∫ x in (π/4+π)..2*π, Real.cos x-Real.sin x) = 2+2*Real.sqrt 2 := by
  rw [trigGap,reverseTrigGap,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_two_pi,Real.sin_two_pi,Real.sin_add_pi,Real.cos_add_pi,Real.sin_pi_div_four,Real.cos_pi_div_four]
  ring

theorem example4 : (∫ x in (0:ℝ)..1, x^2) + (∫ x in (1:ℝ)..2, 2-x) = 5/6 := by
  rw [integral_pow,quarticIntegral (fun x => 2-x) 0 0 0 (-1) 2 1 2 (by intro; ring)]
  norm_num

theorem checkpoint4 : (∫ x in (0:ℝ)..1, Real.sqrt x) + (∫ x in (1:ℝ)..3, 3/2-x/2) = 5/3 := by
  rw [rootUnit,quarticIntegral (fun x => 3/2-x/2) 0 0 0 (-1/2) (3/2) 1 3 (by intro; ring)]
  norm_num

theorem example5 : (∫ y in (0:ℝ)..1, (2-y)-Real.sqrt y) = 5/6 := by
  rw [difference (fun x => 2-x) Real.sqrt (by fun_prop) Real.continuous_sqrt,rootUnit,quarticIntegral (fun x => 2-x) 0 0 0 (-1) 2 0 1 (by intro; ring)]
  norm_num

theorem checkpoint5 : (∫ x in (0:ℝ)..(1), 3-2*x-x^2) = 5/3 := by
  rw [quarticIntegral (fun x => 3-2*x-x^2) 0 0 (-1) (-2) 3 (0) (1) (by intro x; ring)]
  norm_num <;> ring

/-- A parabolic gap in terms of its two zeros. -/
theorem parabolicGap (f : ℝ → ℝ) (k l r : ℝ)
    (h : ∀ x, f x = k*(x-l)*(r-x)) :
    (∫ x in l..r, f x) = k*(r-l)^3/6 := by
  rw [quarticIntegral f 0 0 (-k) (k*(l+r)) (-k*l*r) l r (by intro x; rw [h]; ring)]
  ring

theorem reciprocalSquare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1/x)^2) = 1/a-1/b := by
  have hn (x : ℝ) (hx : x ∈ Set.uIcc a b) : x ≠ 0 := by
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  have hi : ContinuousOn (fun x : ℝ => (1/x)^2) (Set.uIcc a b) :=
    (continuousOn_const.div continuousOn_id hn).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x : ℝ => -(1/x))
    (fun x hx => by
      apply (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) (hn x hx)).neg).congr_deriv
      ring) hi.intervalIntegrable]
  ring

theorem reciprocalContinuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1/x) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact continuousOn_const.div continuousOn_id (by intro x hx; change x ≠ 0; linarith [hx.1])

theorem expScaled (a b k : ℝ) (hk : k ≠ 0) :
    (∫ x in a..b, Real.exp (k*x)) = (Real.exp (k*b)-Real.exp (k*a))/k := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hk, integral_exp,smul_eq_mul]
  ring

theorem sinScaled (a b k : ℝ) (hk : k ≠ 0) :
    (∫ x in a..b, Real.sin (k*x)) = (Real.cos (k*a)-Real.cos (k*b))/k := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hk,integral_sin,smul_eq_mul]
  ring

theorem cosScaled (a b k : ℝ) (hk : k ≠ 0) :
    (∫ x in a..b, Real.cos (k*x)) = (Real.sin (k*b)-Real.sin (k*a))/k := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hk,integral_cos,smul_eq_mul]
  ring

theorem exercise1 : (∫ x in (-2:ℝ)..(2), 1-(x^2-3)) = 32/3 := by
  rw [quarticIntegral (fun x => 1-(x^2-3)) 0 0 (-1) 0 4 (-2) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise2 : (∫ x in (-1:ℝ)..(4), 3*x+4-x^2) = 125/6 := by
  rw [quarticIntegral (fun x => 3*x+4-x^2) 0 0 (-1) 3 4 (-1) (4) (by intro x; ring)]
  norm_num <;> ring

theorem exercise5 : (∫ x in (-3:ℝ)..(3), 9-x^2) = 36 := by
  rw [quarticIntegral (fun x => 9-x^2) 0 0 (-1) 0 9 (-3) (3) (by intro x; ring)]
  norm_num <;> ring

theorem exercise6 : (∫ x in (0:ℝ)..(1), x-x^2) = 1/6 := by
  rw [quarticIntegral (fun x => x-x^2) 0 0 (-1) 1 0 (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise7 : (∫ x in (0:ℝ)..(9), (-x^2+18*x)-x^2) = 243 := by
  rw [quarticIntegral (fun x => (-x^2+18*x)-x^2) 0 0 (-2) 18 0 (0) (9) (by intro x; ring)]
  norm_num <;> ring

/-- Horizontal slices run from the parabola to the line, for 1 ≤ y ≤ 3. -/
theorem exercise15 : (∫ x in (1:ℝ)..(3), (12-x)-x^2) = 34/3 := by
  rw [quarticIntegral (fun x => (12-x)-x^2) 0 0 (-1) (-1) 12 (1) (3) (by intro x; ring)]
  norm_num <;> ring

theorem exercise20 : (∫ x in (-2:ℝ)..(1), x^3-(3*x-2)) = 27/4 := by
  rw [quarticIntegral (fun x => x^3-(3*x-2)) 0 1 0 (-3) 2 (-2) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise22 : (∫ x in (-1:ℝ)..(3/2), (x-x^2)-(-3+x^2)) = 125/24 := by
  rw [quarticIntegral (fun x => (x-x^2)-(-3+x^2)) 0 0 (-2) 1 3 (-1) (3/2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise23 : (∫ x in (-1:ℝ)..(2), x+2-x^2) = 9/2 := by
  rw [quarticIntegral (fun x => x+2-x^2) 0 0 (-1) 1 2 (-1) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise29 : (∫ x in (-3:ℝ)..(0), x^3+2*x^2+1-(-x^2+1)) = 27/4 := by
  rw [quarticIntegral (fun x => x^3+2*x^2+1-(-x^2+1)) 0 1 3 0 0 (-3) (0) (by intro x; ring)]
  norm_num <;> ring

/-- Accumulated excess of marginal revenue over marginal cost through unit 200. -/
theorem exercise49 : (∫ x in (0:ℝ)..(200), (429-2*x)-(0.01*x^2-3*x+229)) = 100000/3 := by
  rw [quarticIntegral (fun x => (429-2*x)-(0.01*x^2-3*x+229)) 0 0 (-1/100) 1 200 (0) (200) (by intro x; ring)]
  norm_num <;> ring

theorem exercise53 : (∫ x in (-3:ℝ)..(1/2), (-x^2-3*x+4)-(x^2+2*x+1)) = 343/24 := by
  rw [quarticIntegral (fun x => (-x^2-3*x+4)-(x^2+2*x+1)) 0 0 (-2) (-5) 3 (-3) (1/2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise3 : (∫ x in ((1-Real.sqrt 5)/2)..0, x^3-(x^2+x)) + (∫ x in (0:ℝ)..((1+Real.sqrt 5)/2), x^2+x-x^3) = 13/12 := by
  rw [quarticIntegral (fun x => x^3-(x^2+x)) 0 1 (-1) (-1) 0 _ _ (by intro; ring),quarticIntegral (fun x => x^2+x-x^3) 0 (-1) 1 1 0 _ _ (by intro; ring)]
  ring_nf
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  nlinarith [congrArg (fun z : ℝ => z^2) h]

theorem exercise4 : (∫ x in (0:ℝ)..π/3, Real.cos x-1/2) + (∫ x in π/3..π, 1/2-Real.cos x) = Real.sqrt 3 + π/6 := by
  rw [difference Real.cos (fun _ => 1/2) Real.continuous_cos continuous_const,difference (fun _ => 1/2) Real.cos continuous_const Real.continuous_cos,integral_cos,integral_cos,intervalIntegral.integral_const,intervalIntegral.integral_const, Real.sin_zero,Real.sin_pi,Real.sin_pi_div_three]
  simp only [smul_eq_mul]
  ring

theorem exercise8 : (∫ x in (1:ℝ)..3, 1/x-(1/x)^2) = Real.log 3-2/3 := by
  have hi := reciprocalContinuous (a:=1) (b:=3) (by norm_num) (by norm_num)
  have hc : ContinuousOn (fun x : ℝ => 1/x) (Set.Icc 1 3) := continuousOn_const.div continuousOn_id (by intro x hx; change x ≠ 0; linarith [hx.1])
  have hs : IntervalIntegrable (fun x : ℝ => (1/x)^2) volume 1 3 :=
    (hc.pow 2).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_sub hi hs,integral_one_div_of_pos (by norm_num) (by norm_num),
    reciprocalSquare (by norm_num) (by norm_num),div_one]
  ring

theorem exercise9 : 2*((∫ x in (0:ℝ)..π/2, Real.cos x-Real.cos x^2) + (∫ x in π/2..π, Real.cos x^2-Real.cos x)) = 4 := by
  rw [difference Real.cos (fun x => Real.cos x^2) Real.continuous_cos (by fun_prop),difference (fun x => Real.cos x^2) Real.cos (by fun_prop) Real.continuous_cos,integral_cos,integral_cos,integral_cos_sq,integral_cos_sq,Real.sin_zero,Real.sin_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

theorem exercise10 : (∫ x in (0:ℝ)..1, Real.exp x-Real.exp (2*x-1)) = (Real.exp 1+Real.exp (-1))/2-1 := by
  rw [difference Real.exp (fun x => Real.exp (2*x-1)) Real.continuous_exp (by fun_prop),integral_exp]
  have he (x : ℝ) : Real.exp (2*x-1) = Real.exp (-1)*Real.exp (2*x) := by rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,expScaled _ _ _ (by norm_num),Real.exp_zero]
  norm_num
  have hs : Real.exp (-1)*Real.exp 2 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  linarith

theorem exercise11 : 2*(∫ x in (0:ℝ)..1, Real.exp x-Real.exp (-x)) = 2*(Real.exp 1+Real.exp (-1)-2) := by
  rw [difference Real.exp (fun x => Real.exp (-x)) Real.continuous_exp (by fun_prop),intervalIntegral.integral_comp_neg Real.exp,integral_exp,integral_exp,neg_zero,Real.exp_zero]
  ring

theorem exercise12 : 2*(∫ x in (0:ℝ)..1, Real.exp 1-Real.exp x) = 2 := by
  rw [difference (fun _ => Real.exp 1) Real.exp continuous_const Real.continuous_exp,intervalIntegral.integral_const,smul_eq_mul,integral_exp,Real.exp_zero]
  ring

theorem exercise13 : 2*(∫ x in (0:ℝ)..1, x-x^2) = 1/3 := by
  rw [exercise6]; norm_num

theorem exercise14 : (∫ x in (0:ℝ)..(1/2), Real.sin (π*x)-2*x) = 1/π-1/4 := by
  rw [difference (fun x => Real.sin (π*x)) (fun x => 2*x) (by fun_prop) (by fun_prop),sinScaled _ _ _ Real.pi_ne_zero,intervalIntegral.integral_const_mul,integral_id,mul_zero,Real.cos_zero,show π*(1/2)=π/2 by ring,Real.cos_pi_div_two]
  ring

theorem exercise16 : (∫ x in -π..(π/4-π), Real.sin x-Real.cos x) + (∫ x in (π/4-π)..π/4, Real.cos x-Real.sin x) + (∫ x in π/4..π, Real.sin x-Real.cos x) = 4*Real.sqrt 2 := by
  rw [trigGap,reverseTrigGap,trigGap,Real.cos_neg,Real.sin_neg,Real.cos_pi,Real.sin_pi,Real.sin_sub_pi,Real.cos_sub_pi,Real.cos_pi_div_four,Real.sin_pi_div_four]
  ring

theorem exercise17 : (∫ x in (-1:ℝ)..0, x^2-2*x-x^3)+(∫ x in (0:ℝ)..1, x^3-(x^2-2*x)) = 5/2 := by
  rw [quarticIntegral (fun x => x^2-2*x-x^3) 0 (-1) 1 (-2) 0 _ _ (by intro; ring),quarticIntegral (fun x => x^3-(x^2-2*x)) 0 1 (-1) 2 0 _ _ (by intro; ring)]
  norm_num

/-- Translate x by one and exploit symmetry around the midpoint. -/
theorem exercise18 : 2*((∫ x in (0:ℝ)..Real.sqrt 2, 2-x^2)+(∫ x in Real.sqrt 2..2, x^2-2)) = (16*Real.sqrt 2-8)/3 := by
  rw [quarticIntegral (fun x => 2-x^2) 0 0 (-1) 0 2 _ _ (by intro; ring),quarticIntegral (fun x => x^2-2) 0 0 1 0 (-2) _ _ (by intro; ring)]
  have h : Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 := by rw [pow_succ,Real.sq_sqrt (by norm_num)]
  rw [h]
  ring

theorem exercise19 : 2*(∫ x in (0:ℝ)..1, 4*x-(x^3+3*x)) = 1/2 := by
  rw [quarticIntegral (fun x => 4*x-(x^3+3*x)) 0 (-1) 0 1 0 _ _ (by intro; ring)]
  norm_num

theorem exercise21 : 2*(∫ x in (0:ℝ)..Real.sqrt 3, 2*x-(x^3-x)) = 9/2 := by
  rw [quarticIntegral (fun x => 2*x-(x^3-x)) 0 (-1) 0 3 0 _ _ (by intro; ring)]
  rw [show Real.sqrt 3 ^ 4 = 3^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)],Real.sq_sqrt (by norm_num)]
  norm_num

theorem exercise24 : 2*(∫ x in (0:ℝ)..(Real.sqrt 3-1), (2-x^2)/2-x) = 2*Real.sqrt 3-8/3 := by
  rw [quarticIntegral (fun x => (2-x^2)/2-x) 0 0 (-1/2) (-1) 1 _ _ (by intro; ring)]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [congrArg (fun z => z*Real.sqrt 3) h]

theorem exercise25 : (∫ y in -(π/2)..π/6, Real.cos (2*y)-Real.sin y)+(∫ y in π/6..π/2, Real.sin y-Real.cos (2*y)) = 3*Real.sqrt 3/2 := by
  rw [difference (fun x => Real.cos (2*x)) Real.sin (by fun_prop) Real.continuous_sin,difference Real.sin (fun x => Real.cos (2*x)) Real.continuous_sin (by fun_prop),cosScaled _ _ _ (by norm_num),cosScaled _ _ _ (by norm_num),integral_sin,integral_sin,show 2*(π/6)=π/3 by ring,show 2*(π/2)=π by ring,show 2* -(π/2) = -π by ring,Real.sin_neg,Real.cos_neg,Real.sin_pi,Real.cos_pi_div_two,Real.sin_pi_div_three,Real.cos_pi_div_six]
  ring

theorem exercise26 : (∫ y in (0:ℝ)..1, y^4-y^5) = 1/30 := by
  rw [difference (fun x => x^4) (fun x => x^5) (by fun_prop) (by fun_prop),integral_pow,integral_pow]
  norm_num

theorem exercise27 : (∫ x in (0:ℝ)..1, Real.exp x-x*Real.exp x) = Real.exp 1-2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => (2-t)*Real.exp t) (fun x _ => by apply (((hasDerivAt_id' x).const_sub 2).mul (Real.hasDerivAt_exp x)).congr_deriv; ring) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [Real.exp_zero]
  ring

theorem exercise28 : (∫ x in (-1:ℝ)..1, x^4-x^6) = 4/35 := by
  rw [difference (fun x => x^4) (fun x => x^6) (by fun_prop) (by fun_prop),integral_pow,integral_pow]
  norm_num

theorem exercise30 : 2*(∫ x in (0:ℝ)..((1+Real.sqrt 5)/2), x-(x^2-1)) = (7+5*Real.sqrt 5)/6 := by
  rw [quarticIntegral (fun x => x-(x^2-1)) 0 0 (-1) 1 1 _ _ (by intro; ring)]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  nlinarith [congrArg (fun z => z*Real.sqrt 5) h]

theorem exercise31 : (∫ x in (1/3:ℝ)..1, 4-3*x-1/x) = 4/3-Real.log 3 := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (reciprocalContinuous (by norm_num) (by norm_num)),integral_one_div_of_pos (by norm_num) (by norm_num),quarticIntegral (fun x => 4-3*x) 0 0 0 (-3) 4 _ _ (by intro; ring)]
  norm_num

theorem exercise32 : (∫ x in -(π/6)..π/6, Real.cos x ^ 3-Real.sin x) = 11/12 := by
  rw [difference (fun x => Real.cos x ^ 3) Real.sin (by fun_prop) Real.continuous_sin,integral_cos_pow_three,integral_sin,Real.sin_neg,Real.cos_neg,Real.sin_pi_div_six]
  ring

theorem exercise33 : (∫ x in (0:ℝ)..1, x^3-3*x^2+2*x)+(∫ x in (1:ℝ)..2, -x^3+3*x^2-2*x) = 1/2 := by
  rw [quarticIntegral (fun x => x^3-3*x^2+2*x) 0 1 (-3) 2 0 _ _ (by intro; ring),quarticIntegral (fun x => -x^3+3*x^2-2*x) 0 (-1) 3 (-2) 0 _ _ (by intro; ring)]
  norm_num

theorem exercise34 : (∫ x in -(π/4)..π/4, 2*Real.cos (3*x)^3+1) = π/2+5*Real.sqrt 2/9 := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 3) (by norm_num : (3:ℝ) ≠ 0),integral_cos_pow_three,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  · rw [show 3*(π/4)=π-π/4 by ring,show 3* -(π/4)= -(π-π/4) by ring,Real.sin_neg,Real.sin_pi_sub,Real.sin_pi_div_four]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [congrArg (fun z => z*Real.sqrt 2) h]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem exercise35 : 2*(∫ y in (0:ℝ)..1, 2*y-(y+y^3)) = 1/2 := by
  rw [quarticIntegral (fun x => 2*x-(x+x^3)) 0 (-1) 0 1 0 _ _ (by intro; ring)]
  norm_num

theorem exercise36 : (∫ x in (-1:ℝ)..1, Real.sqrt (1-x^2)-(x^2-1)) = π/2+4/3 := by
  rw [difference (fun x => Real.sqrt (1-x^2)) (fun x => x^2-1) (by fun_prop) (by fun_prop),integral_sqrt_one_sub_sq,quarticIntegral (fun x => x^2-1) 0 0 1 0 (-1) _ _ (by intro; ring)]
  ring

def asinPrimitive (x : ℝ) := x*Real.arcsin x + Real.sqrt (1-x^2)
def circlePrimitive (x : ℝ) := (Real.arcsin x+x*Real.sqrt (1-x^2))/2

theorem asinIntegral {a b : ℝ} (l : -1 ≤ a) (h : a ≤ b) (r : b ≤ 1) :
    (∫ x in a..b, Real.arcsin x) = asinPrimitive b - asinPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
  · exact ((continuous_id.mul Real.continuous_arcsin).add (by fun_prop :
      Continuous (fun t : ℝ => Real.sqrt (1-t^2)))).continuousOn
  · intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have hs := Real.sqrt_pos.mpr hp
    unfold asinPrimitive
    apply (((hasDerivAt_id' x).mul (Real.hasDerivAt_arcsin (by linarith [hx.1])
      (by linarith [hx.2]))).add (((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne')).congr_deriv
    field_simp
    <;> ring
  · exact Real.continuous_arcsin.intervalIntegrable _ _

theorem circleIntegral {a b : ℝ} (l : -1 ≤ a) (h : a ≤ b) (r : b ≤ 1) :
    (∫ x in a..b, Real.sqrt (1-x^2)) = circlePrimitive b - circlePrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
  · unfold circlePrimitive
    fun_prop
  · intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have hs := Real.sqrt_pos.mpr hp
    unfold circlePrimitive
    apply (((Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).add
      ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne'))).div_const 2).congr_deriv
    field_simp
    <;> rw [Real.sq_sqrt hp.le] <;> ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem exercise37 :
    (∫ x in (-1:ℝ)..(Real.sqrt 2/2), Real.arccos x-Real.arcsin x) +
    (∫ x in (Real.sqrt 2/2)..1, Real.arcsin x-Real.arccos x) = 2*π-2*Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : -1 ≤ Real.sqrt 2/2 := by linarith [Real.sqrt_nonneg 2]
  have hr : Real.sqrt 2/2 ≤ 1 := by nlinarith
  have he : Real.arcsin (Real.sqrt 2/2) = π/4 := by
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hq : Real.sqrt (1-(Real.sqrt 2/2)^2) = Real.sqrt 2/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).2
    nlinarith
  simp_rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  rw [difference (fun t => π/2-Real.arcsin t) Real.arcsin (by fun_prop) Real.continuous_arcsin,
    difference Real.arcsin (fun t => π/2-Real.arcsin t) Real.continuous_arcsin (by fun_prop),
    difference (fun _ => π/2) Real.arcsin continuous_const Real.continuous_arcsin,
    difference (fun _ => π/2) Real.arcsin continuous_const Real.continuous_arcsin,
    asinIntegral (by norm_num) hl hr,asinIntegral hl hr (by norm_num),
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  norm_num [asinPrimitive,he,hq,smul_eq_mul,Real.arcsin_neg_one,Real.arcsin_one] <;> ring

/-- Eliminate both exponential endpoint values via the intersection equations. -/
theorem exercise38 (a b : ℝ) (ha : Real.exp a = a+2) (hb : Real.exp b = b+2) :
    (∫ y in a..b, y+2-Real.exp y) = (b^2-a^2)/2+(b-a) := by
  rw [difference (fun y => y+2) Real.exp (by fun_prop) Real.continuous_exp,integral_exp,
    quarticIntegral (fun y => y+2) 0 0 0 1 2 a b (by intro; ring),ha,hb]
  ring

theorem exercise39 (r : ℝ) (hr : 0 < r) (he : r^2 = (Real.sqrt 5-1)/2) :
    (∫ x in -r..r, Real.sqrt (1-x^2)-x^2) = Real.arcsin r+r^3/3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hr4 : (r^2)^2 = 1-r^2 := by rw [he]; nlinarith
  have hu : r ≤ 1 := by nlinarith [sq_nonneg (r^2)]
  have heq : Real.sqrt (1-r^2) = r^2 := by rw [← hr4,Real.sqrt_sq (sq_nonneg _)]
  rw [difference (fun x => Real.sqrt (1-x^2)) (fun x => x^2) (by fun_prop) (by fun_prop),
    circleIntegral (by linarith) (by linarith) hu,integral_pow]
  simp only [circlePrimitive,neg_sq,heq,Real.arcsin_neg]
  norm_num <;> ring

theorem exercise40 :
    (∫ x in ((-23-Real.sqrt 421)/18)..((-23+Real.sqrt 421)/18),
      (x+24)/3-(3*x^2+8*x+9)) = 421*Real.sqrt 421/1458 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 421)
  rw [parabolicGap (fun x => (x+24)/3-(3*x^2+8*x+9)) 3 ((-23-Real.sqrt 421)/18) ((-23+Real.sqrt 421)/18) (by intro x; nlinarith)]
  nlinarith [congrArg (fun z => z*Real.sqrt 421) hs]

/-- The two intersections lie on distinct branches of the hyperbola. -/
theorem exercise41 (x y : ℝ) (hx : x = Real.sqrt (4-y^2)) (hy : y^2 = 1+x^2) :
    x = Real.sqrt (3/2) ∧ y^2 = 5/2 := by
  have hp : 0 ≤ 4-y^2 := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hx
    rw [hx] at hy
    linarith
  have he : x^2 = 4-y^2 := by rw [hx,Real.sq_sqrt hp]
  have hv : y^2 = 5/2 := by linarith
  exact ⟨by rw [hx,hv]; norm_num,hv⟩

theorem exercise41Branches (x : ℝ) : ¬ (0:ℝ)^2 = 1+x^2 := by nlinarith [sq_nonneg x]

theorem exercise42 : (∫ y in (0:ℝ)..9, 3*y-y^(3/2:ℝ)) = 243/10 := by
  have hp : (9:ℝ)^(3/2+1:ℝ) = 243 := by
    rw [show (9:ℝ) = 3^2 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hc : Continuous (fun y : ℝ => y^(3/2:ℝ)) :=
    continuous_id.rpow_const (by intro; right; norm_num)
  rw [difference (fun y => 3*y) _ (by fun_prop) hc,integral_rpow (Or.inl (by norm_num)),
    hp,Real.zero_rpow (by norm_num),intervalIntegral.integral_const_mul,integral_id]
  norm_num

def trigPrimitive (x : ℝ) :=
  -Real.cos x + Real.cos x ^ 3/3 + 2*x + Real.log (Real.cos x)

theorem trigPrimitiveDerivative (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt trigPrimitive (Real.sin x ^ 3 + 2 - Real.tan x) x := by
  unfold trigPrimitive
  apply ((((Real.hasDerivAt_cos x).neg.add (((Real.hasDerivAt_cos x).pow 3).div_const 3)).add
    ((hasDerivAt_id' x).const_mul 2)).add ((Real.hasDerivAt_cos x).log hx)).congr_deriv
  rw [Real.tan_eq_sin_div_cos]
  have h := congrArg (fun z : ℝ => z*Real.sin x) (Real.sin_sq_add_cos_sq x)
  ring_nf at h ⊢
  linarith

theorem trigPiece {a b : ℝ} (ha : -1.5 ≤ a) (hb : b ≤ 1.5) (hab : a ≤ b) :
    (∫ x in a..b, Real.sin x ^ 3 + 2 - Real.tan x) = trigPrimitive b-trigPrimitive a := by
  have hc (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three,hx.1],by linarith [Real.pi_gt_three,hx.2]⟩).ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hab]
    exact fun x hx => trigPrimitiveDerivative x (hc x hx)
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hs : ContinuousOn (fun x : ℝ => Real.sin x ^ 3 + 2) (Set.Icc a b) := by fun_prop
    have ht : ContinuousOn Real.tan (Set.Icc a b) :=
      fun x hx => (Real.hasDerivAt_tan (hc x hx)).continuousAt.continuousWithinAt
    exact hs.sub ht

/-- Use the crossing c as a parameter to avoid rounding in the integral. -/
theorem exercise43 (c : ℝ) (ha : -1.5 ≤ c) (hb : c ≤ 1.5) :
    (∫ x in (-1.5:ℝ)..c, Real.sin x ^ 3 + 2 - Real.tan x) -
    (∫ x in c..1.5, Real.sin x ^ 3 + 2 - Real.tan x) =
    2*trigPrimitive c-trigPrimitive (-1.5)-trigPrimitive 1.5 := by
  rw [trigPiece le_rfl hb ha,trigPiece ha le_rfl hb]
  ring

theorem exercise44 :
    2*(∫ x in (0:ℝ)..(Real.sqrt 2/2), Real.sqrt (1-x^2)-x) = π/4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : Real.arcsin (Real.sqrt 2/2) = π/4 := by
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hq : Real.sqrt (1-(Real.sqrt 2/2)^2) = Real.sqrt 2/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).2
    nlinarith
  rw [difference (fun x => Real.sqrt (1-x^2)) (fun x => x) (by fun_prop) (by fun_prop),
    circleIntegral (by norm_num) (by positivity) (by nlinarith),integral_id]
  norm_num [circlePrimitive,he,hq] <;> ring

theorem exercise45 : (∫ x in (-1:ℝ)..0, Real.sqrt (1-x^2)-(x^2+2*x+1)) = π/4-1/3 := by
  rw [difference (fun x => Real.sqrt (1-x^2)) (fun x => x^2+2*x+1) (by fun_prop) (by fun_prop),
    circleIntegral (by norm_num) (by norm_num) (by norm_num),
    quarticIntegral (fun x => x^2+2*x+1) 0 0 1 2 1 _ _ (by intro; ring)]
  norm_num [circlePrimitive,Real.arcsin_neg_one] <;> ring

theorem exercise46 :
    (∫ y in ((-3-Real.sqrt 33)/4)..((-3+Real.sqrt 33)/4),
      (4-y^2)-(1+3*y+y^2)) = 11*Real.sqrt 33/8 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  rw [parabolicGap (fun x => (4-x^2)-(1+3*x+x^2)) 2 ((-3-Real.sqrt 33)/4) ((-3+Real.sqrt 33)/4) (by intro x; nlinarith)]
  nlinarith [congrArg (fun z => z*Real.sqrt 33) hs]

theorem exercise47 (c : ℝ) (hc : Real.cos c = Real.exp c) :
    (∫ x in -π..c, Real.exp x-Real.cos x) + (∫ x in c..0, Real.cos x-Real.exp x) =
    2*(Real.cos c-Real.sin c)-Real.exp (-π)-1 := by
  rw [difference _ _ Real.continuous_exp Real.continuous_cos,
    difference _ _ Real.continuous_cos Real.continuous_exp,integral_exp,integral_exp,
    integral_cos,integral_cos,Real.sin_neg,Real.sin_pi,Real.sin_zero,Real.exp_zero,hc]
  ring

theorem exercise48 : (∫ x in (-1:ℝ)..1, Real.sqrt (1-x^2))-2*(∫ x in (0:ℝ)..1, 1-x) = π/2-1 := by
  rw [integral_sqrt_one_sub_sq,quarticIntegral (fun x => 1-x) 0 0 0 (-1) 1 _ _ (by intro; ring)]
  ring

theorem exercise50 :
    (∫ x in (0:ℝ)..550, (60-0.1*x)-(1000*Real.exp (-x)+5)) = 14125+1000*Real.exp (-550) := by
  have h : (fun x : ℝ => (60-0.1*x)-(1000*Real.exp (-x)+5)) =
      (fun x => (55-0.1*x)-1000*Real.exp (-x)) := by funext; ring
  rw [h,difference (fun x => 55-0.1*x) (fun x => 1000*Real.exp (-x)) (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg Real.exp,
    integral_exp,neg_zero,Real.exp_zero,quarticIntegral (fun x => 55-0.1*x) 0 0 0 (-0.1) 55 0 550 (by intro; ring)]
  ring

def lead (t : ℝ) := t - Real.sin (π/2*t)/(π/2) -
  (t/2*Real.arctan (t/4)-Real.log (1+(t/4)^2))

theorem leadDerivative (t : ℝ) :
    HasDerivAt lead (1-Real.cos (π/2*t)-1/2*Real.arctan (t/4)) t := by
  have ht := hasDerivAt_id' t
  have h := ht.div_const 4
  have hp : 1+(t/4)^2 ≠ 0 := by positivity
  unfold lead
  apply ((ht.sub (((ht.const_mul (π/2)).sin).div_const (π/2))).sub
    (((ht.div_const 2).mul ((Real.hasDerivAt_arctan (t/4)).comp t h)).sub
      (((h.pow 2).const_add 1).log hp))).congr_deriv
  simp only [Pi.pow_apply,Function.comp_apply]
  field_simp
  <;> ring

theorem racePiece (a b : ℝ) :
    (∫ t in a..b, 1-Real.cos (π/2*t)-1/2*Real.arctan (t/4)) = lead b-lead a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => leadDerivative t)
  apply Continuous.intervalIntegrable
  fun_prop

/-- With the early and late speed crossings a and b, subtract the initial
negative lead change from the subsequent positive change. -/
theorem exercise51 (a b : ℝ) :
    (∫ t in a..b, 1-Real.cos (π/2*t)-1/2*Real.arctan (t/4)) -
    (∫ t in (0:ℝ)..a, 1-Real.cos (π/2*t)-1/2*Real.arctan (t/4)) =
    lead b-2*lead a := by
  rw [racePiece,racePiece,show lead 0 = 0 by norm_num [lead]]
  ring

theorem exercise52 :
    (∫ t in (0:ℝ)..1, 1/2-1/2*Real.cos (2*π*t)) = 1/2 ∧
    (∫ t in (0:ℝ)..1, t) = 1/2 := by
  rw [difference (fun _ => 1/2) (fun t => 1/2*Real.cos (2*π*t)) continuous_const (by fun_prop),
    intervalIntegral.integral_const_mul,cosScaled _ _ _ (by positivity),
    intervalIntegral.integral_const,smul_eq_mul,integral_id,mul_one,mul_zero,
    Real.sin_two_pi,Real.sin_zero]
  norm_num

theorem exercise54 :
    (∫ x in (0:ℝ)..1, x^(1/5:ℝ)-x^4) = 19/30 ∧
    (∫ y in (0:ℝ)..1, y^(1/4:ℝ)-y^5) = 19/30 := by
  constructor
  · rw [difference (fun x => x^(1/5:ℝ)) (fun x => x^4)
      (continuous_id.rpow_const (by intro; right; norm_num)) (by fun_prop),
      powerUnit _ (by norm_num),integral_pow]
    norm_num
  · rw [difference (fun y => y^(1/4:ℝ)) (fun y => y^5)
      (continuous_id.rpow_const (by intro; right; norm_num)) (by fun_prop),
      powerUnit _ (by norm_num),integral_pow]
    norm_num

theorem exercise55 :
    (∫ y in (1-Real.sqrt 3)..(1+Real.sqrt 3), 2*y-(y^2-2)) = 4*Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [parabolicGap (fun y => 2*y-(y^2-2)) 1 (1-Real.sqrt 3) (1+Real.sqrt 3) (by intro; nlinarith)]
  nlinarith [congrArg (fun z => z*Real.sqrt 3) hs]

theorem exercise56 :
    (∫ x in (-1:ℝ)..1, (2:ℝ))-2*(∫ x in (-1:ℝ)..1, Real.sqrt (1-x^2)) = 4-π := by
  rw [intervalIntegral.integral_const,smul_eq_mul,integral_sqrt_one_sub_sq]
  ring

theorem exercise57 :
    2*(∫ x in (-1:ℝ)..1, Real.sqrt (1-x^2))-2*(∫ x in (0:ℝ)..(4/5), 1-2*x-(-3/5)) = π-32/25 := by
  rw [integral_sqrt_one_sub_sq,quarticIntegral (fun x => 1-2*x-(-3/5)) 0 0 0 (-2) (8/5) _ _ (by intro; ring)]
  ring

/-! ### 6.2 Slicing, disks and washers -/

def diskVolume (radius : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, π*(radius x)^2
def washerVolume (outer inner : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in a..b, π*((outer x)^2-(inner x)^2)

theorem similarSlices (A h : ℝ) (hh : 0 < h) :
    (∫ x in (0:ℝ)..h, A*(x/h)^2) = A*h/3 := by
  rw [quarticIntegral (fun x => A*(x/h)^2) 0 0 (A/h^2) 0 0 0 h (by intro; ring)]
  field_simp
  <;> ring

theorem example6 (a h : ℝ) (hh : 0 < h) :
    (∫ x in (0:ℝ)..h, (a*x/h)^2) = a^2*h/3 := by
  rw [← similarSlices (a^2) h hh]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem checkpoint6 (r h : ℝ) (hh : 0 < h) :
    diskVolume (fun x => r*x/h) 0 h = π*r^2*h/3 := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,example6 _ _ hh]
  ring

theorem rootDisk (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (h : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    diskVolume (fun x => Real.sqrt (f x)) a b = π*(∫ x in a..b, f x) := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun x hx => Real.sq_sqrt (h x hx)

theorem example8 : diskVolume Real.sqrt 1 4 = 15*π/2 := by
  rw [rootDisk (fun x => x) 1 4 (by norm_num) (by intro x hx; linarith [hx.1]),integral_id]
  ring

theorem checkpoint8 : diskVolume (fun x => Real.sqrt (4-x)) 0 4 = 8*π := by
  rw [rootDisk (fun x => 4-x) 0 4 (by norm_num) (by intro x hx; linarith [hx.2]),
    quarticIntegral (fun x => 4-x) 0 0 0 (-1) 4 0 4 (by intro; ring)]
  ring

theorem example9 : diskVolume (fun y => Real.sqrt (4-y)) 0 4 = 8*π := checkpoint8
theorem checkpoint9 : diskVolume Real.sqrt 1 4 = 15*π/2 := example8

theorem checkpoint7 : diskVolume (fun x => 1/x) 1 2 = π/2 := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,reciprocalSquare (by norm_num) (by norm_num)]
  ring

theorem inverseWasher (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    washerVolume (fun x => x) (fun x => 1/x) a b = π*((b^3-a^3)/3-(1/a-1/b)) := by
  have hc : ContinuousOn (fun x : ℝ => 1/x) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (by intro x hx; change x ≠ 0; linarith [hx.1])
  have hs : IntervalIntegrable (fun x : ℝ => (1/x)^2) volume a b :=
    (hc.pow 2).intervalIntegrable_of_Icc hab
  have hp : IntervalIntegrable (fun x : ℝ => x^2) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  unfold washerVolume
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hp hs,
    reciprocalSquare ha hab,integral_pow]
  norm_num

theorem example10 : washerVolume (fun x => x) (fun x => 1/x) 1 4 = 81*π/4 := by
  rw [inverseWasher _ _ (by norm_num) (by norm_num)]
  ring

theorem checkpoint10 : washerVolume (fun x => x) (fun x => 1/x) 1 3 = 8*π := by
  rw [inverseWasher _ _ (by norm_num) (by norm_num)]
  ring

theorem exercise59 (r h : ℝ) (hh : 0 < h) :
    diskVolume (fun x => r*x/h) 0 h = π*r^2*h/3 := checkpoint6 r h hh

theorem exercise60 (a : ℝ) (ha : 0 < a) :
    (∫ x in (0:ℝ)..(a*Real.sqrt (2/3)), (Real.sqrt 3*a^2/4)*(x/(a*Real.sqrt (2/3)))^2) =
      a^3*Real.sqrt 2/12 := by
  rw [similarSlices _ _ (by positivity)]
  have he : Real.sqrt 3 * Real.sqrt (2/3) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [← he]
  ring

theorem exercise61 (a b h : ℝ) (hh : 0 < h) :
    diskVolume (fun x => a+(b-a)*x/h) 0 h = π*h*(a^2+a*b+b^2)/3 := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,quarticIntegral (fun x => (a+(b-a)*x/h)^2)
    0 0 ((b-a)^2/h^2) (2*a*(b-a)/h) (a^2) 0 h (by intro; ring)]
  field_simp
  <;> ring

theorem exercise62 (radius : ℝ → ℝ) (a b : ℝ) :
    washerVolume radius (fun _ => 0) a b = diskVolume radius a b := by
  simp [washerVolume,diskVolume]

theorem exercise63 : (∫ x in (0:ℝ)..6, (2*x/6)^2) = 8 := by
  rw [example6 _ _ (by norm_num)]
  norm_num

theorem exercise64 : (∫ x in (0:ℝ)..4, (2*3)*(x/4)^2) = 8 := by
  rw [similarSlices _ _ (by norm_num)]
  norm_num

theorem exercise65 : (∫ x in (0:ℝ)..(4*Real.sqrt (2/3)),
    (Real.sqrt 3*4^2/4)*(x/(4*Real.sqrt (2/3)))^2) = 16*Real.sqrt 2/3 := by
  rw [exercise60 _ (by norm_num)]
  ring

theorem exercise66 :
    (∫ x in (0:ℝ)..5, (6*Real.sqrt (8^2-3^2)/2)*(x/5)^2) = 5*Real.sqrt 55 := by
  rw [similarSlices _ _ (by norm_num),show (8:ℝ)^2-3^2=55 by norm_num]
  ring

theorem exercise67 (r h : ℝ) (hh : 0 < h) :
    diskVolume (fun x => r*x/h) 0 h - diskVolume (fun x => (r/2)*x/(h/2)) 0 (h/2) =
    7*π*r^2*h/24 := by
  rw [exercise59 _ _ hh,exercise59 _ _ (by positivity)]
  ring

theorem example7 : (∫ x in (1:ℝ)..(4), π*(x^2-4*x+5)^2) = 78*π/5 := by
  rw [quarticIntegral (fun x => π*(x^2-4*x+5)^2) (π) (-8*π) (26*π) (-40*π) (25*π) (1) (4) (by intro x; ring)]
  norm_num <;> ring

theorem example11 : (∫ x in (0:ℝ)..(4), π*((6-x)^2-2^2)) = 160*π/3 := by
  rw [quarticIntegral (fun x => π*((6-x)^2-2^2)) 0 0 (π) (-12*π) (32*π) (0) (4) (by intro x; ring)]
  norm_num <;> ring

theorem checkpoint11 : (∫ x in (0:ℝ)..(3), π*((x+3)^2-1^2)) = 60*π := by
  rw [quarticIntegral (fun x => π*((x+3)^2-1^2)) 0 0 (π) (6*π) (8*π) (0) (3) (by intro x; ring)]
  norm_num <;> ring

theorem exercise58 (r : ℝ) : (∫ x in (-r:ℝ)..(r), π*(r^2-x^2)) = 4*π*r^3/3 := by
  rw [quarticIntegral (fun x => π*(r^2-x^2)) 0 0 (-π) 0 (π*r^2) (-r) (r) (by intro x; ring)]
  ring

theorem exercise68 (a : ℝ) : (∫ x in (-a:ℝ)..(a), 4*(a^2-x^2)) = 16*a^3/3 := by
  rw [quarticIntegral (fun x => 4*(a^2-x^2)) 0 0 (-4) 0 (4*a^2) (-a) (a) (by intro x; ring)]
  ring

theorem exercise69 : (∫ x in (0:ℝ)..(1), π/2*((1-x)/2)^2) = π/24 := by
  rw [quarticIntegral (fun x => π/2*((1-x)/2)^2) 0 0 (π/8) (-π/4) (π/8) (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise70 : (∫ x in (0:ℝ)..(1), (1-x^2)^2) = 8/15 := by
  rw [quarticIntegral (fun x => (1-x^2)^2) 1 0 (-2) 0 1 (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise71 : (∫ x in (0:ℝ)..(1), 4*(1-x)) = 2 := by
  rw [quarticIntegral (fun x => 4*(1-x)) 0 0 0 (-4) 4 (0) (1) (by intro x; ring)]
  norm_num <;> ring

/-- The base interval is one leg of each right isosceles triangle. -/
theorem exercise72 : (∫ x in (-3:ℝ)..(3), (9-x^2)^2/2) = 648/5 := by
  rw [quarticIntegral (fun x => (9-x^2)^2/2) (1/2) 0 (-9) 0 (81/2) (-3) (3) (by intro x; ring)]
  norm_num <;> ring

theorem exercise73 : (∫ x in (0:ℝ)..(1), π/2*((x-x^2)/2)^2) = π/240 := by
  rw [quarticIntegral (fun x => π/2*((x-x^2)/2)^2) (π/8) (-π/4) (π/8) 0 0 (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise74 : (∫ x in (0:ℝ)..(8), π*(8-x)^2) = 512*π/3 := by
  rw [quarticIntegral (fun x => π*(8-x)^2) 0 0 (π) (-16*π) (64*π) (0) (8) (by intro x; ring)]
  norm_num <;> ring

theorem exercise75 : (∫ x in (0:ℝ)..(4), π*(2*x^2)^2) = 4096*π/5 := by
  rw [quarticIntegral (fun x => π*(2*x^2)^2) (4*π) 0 0 0 0 (0) (4) (by intro x; ring)]
  norm_num <;> ring

theorem exercise82 : (∫ x in (0:ℝ)..(4), π*(8-2*x)^2) = 256*π/3 := by
  rw [quarticIntegral (fun x => π*(8-2*x)^2) 0 0 (4*π) (-32*π) (64*π) (0) (4) (by intro x; ring)]
  norm_num <;> ring

theorem exercise84 : (∫ x in (0:ℝ)..(3), π*(x/3)) = 3*π/2 := by
  rw [quarticIntegral (fun x => π*(x/3)) 0 0 0 (π/3) 0 (0) (3) (by intro x; ring)]
  norm_num <;> ring

theorem exercise85 : (∫ x in (0:ℝ)..(2), π*(4-x^2)) = 16*π/3 := by
  rw [quarticIntegral (fun x => π*(4-x^2)) 0 0 (-π) 0 (4*π) (0) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise90 : (∫ x in (0:ℝ)..(5), π*((x+6)^2-(x+2)^2)) = 260*π := by
  rw [quarticIntegral (fun x => π*((x+6)^2-(x+2)^2)) 0 0 0 (8*π) (32*π) (0) (5) (by intro x; ring)]
  norm_num <;> ring

theorem exercise91 : (∫ x in (-1:ℝ)..(2), π*((x+2)^2-(x^2)^2)) = 72*π/5 := by
  rw [quarticIntegral (fun x => π*((x+2)^2-(x^2)^2)) (-π) 0 (π) (4*π) (4*π) (-1) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise93 : (∫ x in (-1:ℝ)..(2), π*((4-x^2)^2-(2-x)^2)) = 108*π/5 := by
  rw [quarticIntegral (fun x => π*((4-x^2)^2-(2-x)^2)) (π) 0 (-9*π) (4*π) (12*π) (-1) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise95 : (∫ x in (0:ℝ)..(1), π*(x-(x^2)^2)) = 3*π/10 := by
  rw [quarticIntegral (fun x => π*(x-(x^2)^2)) (-π) 0 0 (π) 0 (0) (1) (by intro x; ring)]
  norm_num <;> ring

theorem exercise98 : (∫ x in (0:ℝ)..(2), π*(4^2-(x^2)^2)) = 128*π/5 := by
  rw [quarticIntegral (fun x => π*(4^2-(x^2)^2)) (-π) 0 0 0 (16*π) (0) (2) (by intro x; ring)]
  norm_num <;> ring

theorem exercise103 (m a b : ℝ) : (∫ x in (a:ℝ)..(b), π*(m*x)^2) = π*m^2*(b^3-a^3)/3 := by
  rw [quarticIntegral (fun x => π*(m*x)^2) 0 0 (π*m^2) 0 0 (a) (b) (by intro x; ring)]
  ring

theorem exercise104 (a b : ℝ) (ha : 0 < a) : (∫ x in (-a:ℝ)..(a), π*b^2*(1-x^2/a^2)) = 4*π*a*b^2/3 := by
  rw [quarticIntegral (fun x => π*b^2*(1-x^2/a^2)) 0 0 (-π*b^2/a^2) 0 (π*b^2) (-a) (a) (by intro x; ring)]
  field_simp <;> ring

theorem exercise105 (a b : ℝ) (hb : 0 < b) : (∫ x in (-b:ℝ)..(b), π*a^2*(1-x^2/b^2)) = 4*π*a^2*b/3 := by
  rw [quarticIntegral (fun x => π*a^2*(1-x^2/b^2)) 0 0 (-π*a^2/b^2) 0 (π*a^2) (-b) (b) (by intro x; ring)]
  field_simp <;> ring

theorem exercise109 (a b : ℝ) (ha : 0 < a) : (∫ x in (-a:ℝ)..(a), π*b^2*(1-x^2/a^2)/2) = 2*π*a*b^2/3 := by
  rw [quarticIntegral (fun x => π*b^2*(1-x^2/a^2)/2) 0 0 (-π*b^2/(2*a^2)) 0 (π*b^2/2) (-a) (a) (by intro x; ring)]
  field_simp <;> ring

/-- The diagram specifies height b as well as base radius b. -/
theorem exercise110 (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : (∫ x in (a:ℝ)..(b), π*(x^2-a^2)) = π*(b-a)^2*(b+2*a)/3 := by
  rw [quarticIntegral (fun x => π*(x^2-a^2)) 0 0 (π) 0 (-π*a^2) (a) (b) (by intro x; ring)]
  ring

theorem exercise111 (r h : ℝ) (hh : 0 ≤ h) (hr : h ≤ r) : (∫ x in (h:ℝ)..(r), 2*π*(r^2-x^2)) = 2*π*(r-h)^2*(2*r+h)/3 := by
  rw [quarticIntegral (fun x => 2*π*(r^2-x^2)) 0 0 (-2*π) 0 (2*π*r^2) (h) (r) (by intro x; ring)]
  ring

/-- Here r is the radius of the cap base, as in the figure. -/
theorem exercise112 (r h : ℝ) (hh : 0 < h) : (∫ x in (0:ℝ)..(h), π*((r^2+h^2)/h*x-x^2)) = π*h*(3*r^2+h^2)/6 := by
  rw [quarticIntegral (fun x => π*((r^2+h^2)/h*x-x^2)) 0 0 (-π) (π*(r^2+h^2)/h) 0 (0) (h) (by intro x; ring)]
  field_simp <;> ring

theorem exercise113 (R h : ℝ) (hh : 0 ≤ h) (hr : h ≤ R) : (∫ x in (-R:ℝ)..(R-h), π*(R^2-x^2)) = 4*π*R^3/3-π*h^2*(3*R-h)/3 := by
  rw [quarticIntegral (fun x => π*(R^2-x^2)) 0 0 (-π) 0 (π*R^2) (-R) (R-h) (by intro x; ring)]
  ring

theorem exercise76 : diskVolume (fun x => Real.exp x+1) 0 1 =
    π*((Real.exp 2-1)/2+2*(Real.exp 1-1)+1) := by
  have he (x : ℝ) : (Real.exp x+1)^2 = Real.exp (2*x)+2*Real.exp x+1 := by
    rw [two_mul,Real.exp_add]
    ring
  unfold diskVolume
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add,intervalIntegral.integral_add,
    expScaled _ _ _ (by norm_num),intervalIntegral.integral_const_mul,integral_exp,
    intervalIntegral.integral_const,smul_eq_mul,mul_one,mul_zero,Real.exp_zero]
  · ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem exercise77 : washerVolume (fun _ => 1) (fun x => x^4) 0 1 = 8*π/9 := by
  unfold washerVolume
  rw [intervalIntegral.integral_const_mul,difference (fun _ => 1^2) (fun x => (x^4)^2)
    continuous_const (by fun_prop),intervalIntegral.integral_const,smul_eq_mul]
  simp_rw [← pow_mul]
  rw [integral_pow]
  norm_num <;> ring

theorem exercise78 : diskVolume Real.sqrt 0 4 = 8*π := by
  rw [rootDisk (fun x => x) 0 4 (by norm_num) (fun _ hx => hx.1),integral_id]
  ring

theorem exercise79 : washerVolume Real.cos Real.sin 0 (π/4) = π/2 := by
  unfold washerVolume
  rw [intervalIntegral.integral_const_mul,integral_cos_sq_sub_sin_sq,
    Real.sin_zero,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [congrArg (fun z => z*π) hs]

theorem exercise80 : washerVolume (fun _ => 3) (fun x => 1/x) (1/3) 2 = 25*π/2 := by
  have hc : ContinuousOn (fun x : ℝ => 1/x) (Set.Icc (1/3) 2) :=
    continuousOn_const.div continuousOn_id (by intro x hx; change x ≠ 0; linarith [hx.1])
  have hs : IntervalIntegrable (fun x : ℝ => (1/x)^2) volume (1/3) 2 :=
    (hc.pow 2).intervalIntegrable_of_Icc (by norm_num)
  unfold washerVolume
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const hs,
    reciprocalSquare (by norm_num) (by norm_num),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem exercise81 :
    (∫ x in (0:ℝ)..5, π*(9-x)^2)-(∫ x in (3:ℝ)..5, π*(x^2-9)) = 207*π := by
  rw [quarticIntegral (fun x => π*(9-x)^2) 0 0 π (-18*π) (81*π) _ _ (by intro; ring),
    quarticIntegral (fun x => π*(x^2-9)) 0 0 π 0 (-9*π) _ _ (by intro; ring)]
  ring

theorem exercise83 : (∫ y in (0:ℝ)..2, π*(1-(y/2)^(2/3:ℝ))) = 4*π/5 := by
  have hc : Continuous (fun y : ℝ => (y/2)^(2/3:ℝ)) :=
    (continuous_id.div_const 2).rpow_const (by intro; right; norm_num)
  rw [intervalIntegral.integral_const_mul,difference (fun _ => 1) _ continuous_const hc,
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_comp_div (fun u : ℝ => u^(2/3:ℝ)) (by norm_num : (2:ℝ) ≠ 0),
    zero_div,div_self (by norm_num : (2:ℝ) ≠ 0),powerUnit _ (by norm_num),smul_eq_mul]
  ring

/-- Below y = 1/2, disks fill the entire radius-three cylinder. -/
theorem exercise86 : 9*π/2 + diskVolume (fun y => 1/y^2-1) (1/2) 1 = 16*π/3 := by
  have hc : ContinuousOn (fun y : ℝ => (1/y^2-1)^2) (Set.Icc (1/2) 1) := by
    apply ContinuousOn.pow
    apply ContinuousOn.sub _ continuousOn_const
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (by intro x hx; change x^2 ≠ 0; exact pow_ne_zero 2 (by linarith [hx.1]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y : ℝ => -1/(3*y^3)+2/y+y) (a:=(1/2:ℝ)) (b:=1)
    (f':=fun y => (1/y^2-1)^2)
    (by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hy
      have hp : 0 < y := by linarith [hy.1]
      apply ((((hasDerivAt_const y (-1:ℝ)).div ((hasDerivAt_pow 3 y).const_mul 3) (by positivity)).add
        ((hasDerivAt_const y (2:ℝ)).div (hasDerivAt_id' y) hp.ne')).add (hasDerivAt_id' y)).congr_deriv
      field_simp
      <;> ring)
    (hc.intervalIntegrable_of_Icc (by norm_num))
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,h]
  ring

theorem exercise87 : diskVolume (fun y => 1/Real.cos y) 0 (π/4) = π := by
  have hab : 0 ≤ π/4 := by positivity
  have hp (y : ℝ) (hy : y ∈ Set.Icc 0 (π/4)) : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hy.1],by linarith [Real.pi_pos,hy.2]⟩).ne'
  have hc : ContinuousOn (fun y => 1/Real.cos y ^ 2) (Set.Icc 0 (π/4)) :=
    continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2) (fun y hy => pow_ne_zero 2 (hp y hy))
  unfold diskVolume
  simp only [div_pow,one_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=Real.tan) (by rw [Set.uIcc_of_le hab]; exact fun y hy => Real.hasDerivAt_tan (hp y hy))
    (hc.intervalIntegrable_of_Icc hab),Real.tan_zero,Real.tan_pi_div_four]
  ring

theorem exercise88 : 4*π/3 + diskVolume (fun y => 1/y-1) (1/3) 1 = π*(4-2*Real.log 3) := by
  have hc : ContinuousOn (fun y : ℝ => (1/y-1)^2) (Set.Icc (1/3) 1) := by
    apply ContinuousOn.pow
    apply ContinuousOn.sub _ continuousOn_const
    exact continuousOn_const.div continuousOn_id (by intro x hx; change x ≠ 0; linarith [hx.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y : ℝ => -1/y-2*Real.log y+y) (a:=(1/3:ℝ)) (b:=1)
    (f':=fun y => (1/y-1)^2)
    (by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1/3:ℝ) ≤ 1)] at hy
      have hp : 0 < y := by linarith [hy.1]
      apply ((((hasDerivAt_const y (-1:ℝ)).div (hasDerivAt_id' y) hp.ne').sub
        ((Real.hasDerivAt_log hp.ne').const_mul 2)).add (hasDerivAt_id' y)).congr_deriv
      field_simp
      <;> ring)
    (hc.intervalIntegrable_of_Icc (by norm_num))
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,h,Real.log_one,one_div (3:ℝ),Real.log_inv]
  ring

theorem exercise89 : diskVolume (fun y => y) 0 2 + diskVolume (fun y => 4-y) 2 4 = 16*π/3 := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const_mul,
    quarticIntegral (fun y => (4-y)^2) 0 0 1 (-8) 16 _ _ (by intro; ring)]
  norm_num <;> ring

theorem unitPowers (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in (0:ℝ)..1, π*(x^a-x^b)) = π*(1/(a+1)-1/(b+1)) := by
  have hc : Continuous (fun x : ℝ => x^a) := continuous_id.rpow_const (by intro; right; exact ha)
  have hd : Continuous (fun x : ℝ => x^b) := continuous_id.rpow_const (by intro; right; exact hb)
  rw [intervalIntegral.integral_const_mul,difference _ _ hc hd,powerUnit _ ha,powerUnit _ hb]

theorem exercise92 : (∫ x in (0:ℝ)..1, π*(x^(4/3:ℝ)-x^(3:ℝ))) = 5*π/28 := by
  rw [unitPowers _ _ (by norm_num) (by norm_num)]
  ring

theorem exercise94 (a : ℝ) : washerVolume Real.cos (fun x => Real.exp (-x)) 0 a =
    π*((Real.cos a * Real.sin a+a)/2-(1-Real.exp (-2*a))/2) := by
  have he (x : ℝ) : Real.exp (-x)^2 = Real.exp (-2*x) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  unfold washerVolume
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,difference (fun x => Real.cos x^2)
    (fun x => Real.exp (-2*x)) (by fun_prop) (by fun_prop),integral_cos_sq,
    expScaled _ _ _ (by norm_num),mul_zero,Real.exp_zero,Real.sin_zero]
  ring

theorem exercise96 : washerVolume (fun x => 5*Real.sin x) Real.sin 0 π = 12*π^2 := by
  unfold washerVolume
  have he (x : ℝ) : (5*Real.sin x)^2 - Real.sin x ^ 2 = 24*Real.sin x ^ 2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_sin_sq,
    Real.sin_pi,Real.sin_zero]
  ring

theorem exercise97 :
    (∫ x in -Real.sqrt (3/2)..Real.sqrt (3/2), π*((4-x^2)-(1+x^2))) = 4*π*Real.sqrt (3/2) := by
  rw [quarticIntegral (fun x => π*((4-x^2)-(1+x^2))) 0 0 (-2*π) 0 (3*π) _ _ (by intro; ring)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)
  nlinarith [congrArg (fun z => z*π*Real.sqrt (3/2)) hs]

theorem exercise99 :
    diskVolume (fun y => (y+1)/2) (-1) 2 + washerVolume (fun y => (y+1)/2) (fun y => y-2) 2 5 = 9*π := by
  unfold diskVolume washerVolume
  rw [quarticIntegral (fun y => π*((y+1)/2)^2) 0 0 (π/4) (π/2) (π/4) _ _ (by intro; ring),
    quarticIntegral (fun y => π*(((y+1)/2)^2-(y-2)^2)) 0 0 (-3*π/4) (9*π/2) (-15*π/4) _ _ (by intro; ring)]
  ring

/-- The two lobes occupy disjoint height intervals. -/
theorem exercise100 : 2*(∫ y in (0:ℝ)..1, π*(y^(2/3:ℝ)-y^(6:ℝ))) = 32*π/35 := by
  rw [unitPowers _ _ (by norm_num) (by norm_num)]
  ring

theorem exercise101 : washerVolume (fun y => Real.exp (2*y)) (fun y => y^2) 0 (Real.log 2) =
    π*(15/4-(Real.log 2)^5/5) := by
  have he (y : ℝ) : Real.exp (2*y)^2 = Real.exp (4*y) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hl : Real.exp (4*Real.log 2) = 16 := by
    rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  unfold washerVolume
  simp_rw [he,← pow_mul]
  rw [intervalIntegral.integral_const_mul,difference (fun y => Real.exp (4*y))
    (fun y => y^(2*2:ℕ)) (by fun_prop) (by fun_prop),expScaled _ _ _ (by norm_num),hl,
    integral_pow,mul_zero,Real.exp_zero]
  norm_num <;> ring

def sectionPrimitive (y : ℝ) := 9*y-y^3/3+Real.exp (-2*y)/2

theorem sectionIntegral (a b : ℝ) :
    (∫ y in a..b, 9-y^2-Real.exp (-2*y)) = sectionPrimitive b-sectionPrimitive a := by
  rw [difference (fun x => 9-x^2) (fun x => Real.exp (-2*x)) (by fun_prop) (by fun_prop),
    quarticIntegral (fun x => 9-x^2) 0 0 (-1) 0 9 _ _ (by intro; ring),
    expScaled _ _ _ (by norm_num)]
  unfold sectionPrimitive
  ring

/-- At the top the exponential is the outer radius. The sign changes
at the crossing c so its signed contribution must be reversed. -/
theorem exercise102 (c : ℝ) :
    π*((∫ y in (0:ℝ)..c, 9-y^2-Real.exp (-2*y)) -
      (∫ y in c..3, 9-y^2-Real.exp (-2*y))) =
    π*(2*sectionPrimitive c-sectionPrimitive 0-sectionPrimitive 3) := by
  rw [sectionIntegral,sectionIntegral]
  ring

theorem exercise102Crossing :
    ∃ c ∈ Set.Icc (0:ℝ) 3, 9-c^2 = Real.exp (-2*c) := by
  let f : ℝ → ℝ := fun y => 9-y^2-Real.exp (-2*y)
  have hc : Continuous f := by unfold f; fun_prop
  have ha : 0 ≤ f 0 := by norm_num [f]
  have hb : f 3 ≤ 0 := by
    unfold f
    linarith [Real.exp_pos (-2*3)]
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' (a:=(0:ℝ)) (b:=3) (by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 3) (f 0) from ⟨hb,ha⟩)
  exact ⟨c,hc',sub_eq_zero.mp he⟩

theorem exercise106 : diskVolume Real.sin 0 π = π^2/2 := by
  unfold diskVolume
  rw [intervalIntegral.integral_const_mul,integral_sin_sq,Real.sin_pi,Real.sin_zero]
  ring

theorem exercise107 :
    washerVolume (fun y => π-Real.arcsin y) Real.arcsin 0 1 = 2*π^2 := by
  have he (y : ℝ) : (π-Real.arcsin y)^2-Real.arcsin y ^ 2 = π^2-2*π*Real.arcsin y := by ring
  unfold washerVolume
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,difference (fun _ => π^2) (fun y => 2*π*Real.arcsin y)
    continuous_const (by fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,asinIntegral (by norm_num) (by norm_num) (by norm_num)]
  norm_num [asinPrimitive,Real.arcsin_one] <;> ring

theorem exercise108 : (∫ x in (0:ℝ)..1, π/2*((x-x^2)/2)^2) = π/240 := exercise73

end PhysicsDegree.IntegralApplications.Areas
end
