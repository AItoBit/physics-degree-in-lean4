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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Integration.Special

/-! ### 5.6 Integrals involving exponentials and logarithms

A derivative certificate identifies an antiderivative on each component
of its real domain. Definite integrals use oriented interval integrals.
For singular endpoints, positivity on the interior can establish
integrability even without continuity of the integrand at the endpoint. -/

open Real MeasureTheory

theorem primitiveConstant {F : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt F y x) (C : ℝ) :
    HasDerivAt (fun t => F t+C) y x := h.add_const C

theorem integrate {f : ℝ → ℝ} (F : ℝ → ℝ) {a b : ℝ} (ab : a ≤ b)
    (d : ∀ x ∈ Set.Icc a b, HasDerivAt F (f x) x)
    (c : ∀ x ∈ Set.Icc a b, ContinuousAt f x) :
    (∫ x in a..b, f x) = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · rw [Set.uIcc_of_le ab]; exact d
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ab]
    exact fun x hx => (c x hx).continuousWithinAt

theorem integrateGlobal {f : ℝ → ℝ} (F : ℝ → ℝ) (a b : ℝ)
    (d : ∀ x, HasDerivAt F (f x) x) (c : Continuous f) :
    (∫ x in a..b, f x) = F b-F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (c.intervalIntegrable _ _)

theorem integratePositive {f : ℝ → ℝ} (F : ℝ → ℝ) {a b : ℝ} (ab : a ≤ b)
    (c : ContinuousOn F (Set.Icc a b))
    (d : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (pos : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    (∫ x in a..b, f x) = F b-F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab c d ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
  exact intervalIntegral.integrableOn_deriv_of_nonneg c d pos

theorem logPrimitive (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => t*(log t-1)) (log x) x := by
  refine ((hasDerivAt_id' x).mul ((hasDerivAt_log hx).sub_const 1)).congr_deriv ?_
  field_simp <;> ring

theorem basePrimitive (b x : ℝ) (hb : 1 < b) :
    HasDerivAt (fun t : ℝ => b^t/log b) (b^x) x := by
  have hp := log_pos hb
  refine (((hasDerivAt_id' x).const_rpow (by linarith : 0 < b)).div_const (log b)).congr_deriv ?_
  field_simp

theorem example37 (x : ℝ) : HasDerivAt (fun t => -exp (-t)) (exp (-x)) x := by
  exact (hasDerivAt_id' x).neg.exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem checkpoint31 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -exp (-2*t^3)/6) (x^2*exp (-2*x^3)) x := by
  refine ((((hasDerivAt_id' x).pow 3).const_mul (-2)).exp.neg.div_const 6).congr_deriv ?_
  norm_num <;> ring

theorem example38 (x : ℝ) :
    HasDerivAt (fun t => 2*(√(1+exp t))^3/3) (exp x*√(1+exp x)) x := by
  have p : 0 < 1+exp x := by positivity
  have h := ((hasDerivAt_exp x).const_add 1).sqrt p.ne'
  refine (((h.pow 3).const_mul 2).div_const 3).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem checkpoint32 (x : ℝ) :
    HasDerivAt (fun t => (3*exp t-2)^3/9) (exp x*(3*exp x-2)^2) x := by
  refine (((((hasDerivAt_exp x).const_mul 3).sub_const 2).pow 3).div_const 9).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem example39 (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (2*t^3)/2) (3*x^2*exp (2*x^3)) x := by
  refine ((((hasDerivAt_id' x).pow 3).const_mul 2).exp.div_const 2).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint33 (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t^4)/2) (2*x^3*exp (x^4)) x := by
  refine (((hasDerivAt_id' x).pow 4).exp.div_const 2).congr_deriv ?_
  norm_num <;> ring

/-- Dollars per tube, with the calibration constant left unrounded. -/
def price (x : ℝ) := 1.5*exp (-0.01*x)+(2.35-1.5*exp (-0.5))

theorem example40 (x : ℝ) :
    HasDerivAt price (-0.015*exp (-0.01*x)) x ∧ price 50=2.35 ∧
    price 100=2.35+1.5*(exp (-1)-exp (-0.5)) := by
  unfold price
  refine ⟨?_,by norm_num <;> ring,by norm_num <;> ring⟩
  refine ((((hasDerivAt_id' x).const_mul (-0.01)).exp.const_mul 1.5).add_const
    (2.35-1.5*exp (-0.5))).congr_deriv ?_
  ring

theorem example41 : (∫ x in (1:ℝ)..2, exp (1-x)) = 1-exp (-1) := by
  rw [integrateGlobal (f:=fun x => exp (1-x)) (fun x => -exp (1-x)) 1 2
    (fun x => ((hasDerivAt_id' x).const_sub 1).exp.neg.congr_deriv (by ring)) (by fun_prop)]
  norm_num <;> ring

theorem checkpoint34 : (∫ x in (0:ℝ)..2, exp (2*x)) = (exp 4-1)/2 := by
  rw [integrateGlobal (f:=fun x => exp (2*x)) (fun x => exp (2*x)/2) 0 2
    (fun x => (((hasDerivAt_id' x).const_mul 2).exp.div_const 2).congr_deriv (by ring)) (by fun_prop)]
  norm_num <;> ring

/-- Population measured in thousands, time in hours. -/
def culture (b t : ℝ) := 10+(b^t-1)/log b

theorem cultureRate (b x : ℝ) (hb : 1 < b) :
    HasDerivAt (culture b) (b^x) x := by
  have p := log_pos hb
  have d := (hasDerivAt_id' x).const_rpow (by linarith : 0 < b)
  refine ((((d.sub_const 1).div_const (log b))).const_add 10).congr_deriv ?_
  field_simp

theorem example42 (t : ℝ) :
    HasDerivAt (culture 3) ((3:ℝ)^t) t ∧ culture 3 0=10 ∧ culture 3 2=10+8/log 3 := by
  exact ⟨cultureRate 3 t (by norm_num),by simp [culture],by norm_num [culture]⟩

theorem checkpoint35 (t : ℝ) :
    HasDerivAt (culture 2) ((2:ℝ)^t) t ∧ culture 2 0=10 ∧ culture 2 3=10+7/log 2 := by
  exact ⟨cultureRate 2 t (by norm_num),by simp [culture],by norm_num [culture]⟩

theorem example43 : 100+(∫ x in (0:ℝ)..10, 2*exp (0.02*x))=100*exp 0.2 := by
  rw [integrateGlobal (f:=fun x => 2*exp (0.02*x)) (fun x => 100*exp (0.02*x)) 0 10
    (fun x => (((hasDerivAt_id' x).const_mul 0.02).exp.const_mul 100).congr_deriv
      (by ring)) (by fun_prop)]
  norm_num <;> ring

theorem checkpoint36 : 100+(∫ x in (0:ℝ)..15, exp (0.01*x))=100*exp 0.15 := by
  rw [integrateGlobal (f:=fun x => exp (0.01*x)) (fun x => 100*exp (0.01*x)) 0 15
    (fun x => (((hasDerivAt_id' x).const_mul 0.01).exp.const_mul 100).congr_deriv
      (by ring)) (by fun_prop)]
  norm_num <;> ring

theorem example44 : (∫ x in (1:ℝ)..2, exp (1/x)/x^2)=exp 1-exp (1/2) := by
  refine (integrate (fun x => -exp (1/x)) (by norm_num : (1:ℝ) ≤ 2) ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    refine ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) p.ne').exp.neg.congr_deriv ?_
    simp only [Pi.div_apply]; ring
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    fun_prop (disch := positivity)
  · norm_num <;> ring

theorem checkpoint37 :
    (∫ x in (1:ℝ)..2, exp (4/x^2)/x^3)=(exp 4-exp 1)/8 := by
  refine (integrate (fun x => -exp (4/x^2)/8) (by norm_num : (1:ℝ) ≤ 2) ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    have d := (hasDerivAt_const x (4:ℝ)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 p.ne')
    refine (d.exp.neg.div_const 8).congr_deriv ?_
    norm_num [Pi.div_apply,Pi.pow_apply] <;> field_simp <;> ring
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    fun_prop (disch := positivity)
  · norm_num <;> ring

theorem example45 (x : ℝ) (h : x ≠ 10) :
    HasDerivAt (fun t => 3*log (t-10)) (3/(x-10)) x := by
  refine ((((hasDerivAt_id' x).sub_const 10).log (sub_ne_zero.mpr h)).const_mul 3).congr_deriv ?_
  ring

theorem checkpoint38 (x : ℝ) (h : x+2 ≠ 0) :
    HasDerivAt (fun t => log (t+2)) (1/(x+2)) x :=
  ((hasDerivAt_id' x).add_const 2).log h

theorem example46 (x : ℝ) (h : x^4+3*x^2 ≠ 0) :
    HasDerivAt (fun t : ℝ => log (t^4+3*t^2)/2) ((2*x^3+3*x)/(x^4+3*x^2)) x := by
  have d := hasDerivAt_id' x
  refine ((((d.pow 4).add ((d.pow 2).const_mul 3)).log h).div_const 2).congr_deriv ?_
  norm_num <;> ring

theorem logBasePrimitive (b x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t*(log t-1)/log b) (Real.logb b x) x :=
  (logPrimitive x hx.ne').div_const (log b)

theorem example47 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t*(log t-1)/log 2) (Real.logb 2 x) x := logBasePrimitive 2 x hx

theorem checkpoint39 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t*(log t-1)/log 3) (Real.logb 3 x) x := logBasePrimitive 3 x hx

theorem example48 : (∫ x in (0:ℝ)..π/2, sin x/(1+cos x))=log 2 := by
  refine (integrate (fun x => -log (1+cos x)) (by positivity : (0:ℝ) ≤ π/2) ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < 1+cos x := by
      linarith [cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
        ⟨by linarith [hx.1,pi_pos],hx.2⟩)]
    exact (((hasDerivAt_cos x).const_add 1).log p.ne').neg.congr_deriv (by ring)
  · intro x hx
    exact continuous_sin.continuousAt.div (continuous_const.add continuous_cos).continuousAt
      (by linarith [cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
        ⟨by linarith [hx.1,pi_pos],hx.2⟩)])
  · norm_num

/-! ### Exercises 320–365 -/

theorem exercise320 (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (2*t)/2) (exp (2*x)) x := by
  refine (((hasDerivAt_id' x).const_mul 2).exp.div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise321 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -exp (-3*t)/3) (exp (-3*x)) x := by
  refine (((hasDerivAt_id' x).const_mul (-3)).exp.neg.div_const 3).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise322 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2:ℝ)^t/log 2) ((2:ℝ)^x) x := basePrimitive 2 x (by norm_num)

theorem exercise323 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -((3:ℝ)^(-t)/log 3)) ((3:ℝ)^(-x)) x :=
  ((basePrimitive 3 (-x) (by norm_num)).comp x (hasDerivAt_id' x).neg).neg.congr_deriv (by ring)

theorem exercise324 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => log t/2) (1/(2*x)) x := by
  refine ((hasDerivAt_log hx).div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise325 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 2*log t) (2/x) x := by
  refine ((hasDerivAt_log hx).const_mul 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise326 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => -(1/t)) (1/x^2) x := by
  refine ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx).neg.congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise327 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 2*√t) (1/√x) x := by
  refine (((hasDerivAt_id' x).sqrt hx.ne').const_mul 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise328 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (log t)^2/2) (log x/x) x := by
  refine (((hasDerivAt_log hx.ne').pow 2).div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise329 (x : ℝ) (hx : 0 < x) (h : log x ≠ 0) :
    HasDerivAt (fun t : ℝ => -(1/log t)) (1/(x*(log x)^2)) x := by
  refine ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_log hx.ne') h).neg.congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise330 (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => log (log t)) (1/(x*log x)) x := by
  refine ((hasDerivAt_log (by linarith : x ≠ 0)).log (log_pos hx).ne').congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise331 (x : ℝ) (hx : 1 < x) (h : log (log x) ≠ 0) :
    HasDerivAt (fun t : ℝ => log (log (log t))) (1/(x*log x*log (log x))) x := by
  refine ((exercise330 x hx).log h).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise332 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => -log (cos t)) (tan x) x := by
  refine ((hasDerivAt_cos x).log hc).neg.congr_deriv ?_
  rw [tan_eq_sin_div_cos]; ring

theorem exercise333 (x : ℝ) (h : x*cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => log (t*cos t)) ((cos x-x*sin x)/(x*cos x)) x := by
  refine (((hasDerivAt_id' x).mul (hasDerivAt_cos x)).log h).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise334 (x : ℝ) (hs : 0 < sin x) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (sin t))^2/2) (log (sin x)/tan x) x := by
  refine ((((hasDerivAt_sin x).log hs.ne').pow 2).div_const 2).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  norm_num <;> field_simp <;> ring

theorem exercise335 (x : ℝ) (hc : 0 < cos x) :
    HasDerivAt (fun t : ℝ => -((log (cos t))^2)/2) (log (cos x)*tan x) x := by
  refine ((((hasDerivAt_cos x).log hc.ne').pow 2).neg.div_const 2).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  norm_num <;> ring

theorem exercise336 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -exp (-(t^2))/2) (x*exp (-(x^2))) x := by
  refine (((hasDerivAt_id' x).pow 2).neg.exp.neg.div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise337 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -exp (-(t^3))/3) (x^2*exp (-(x^3))) x := by
  refine (((hasDerivAt_id' x).pow 3).neg.exp.neg.div_const 3).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise338 (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (sin t)) (exp (sin x)*cos x) x := by
  refine (hasDerivAt_sin x).exp.congr_deriv ?_
  rfl

theorem exercise339 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => exp (tan t)) (exp (tan x)*(1/cos x)^2) x := by
  refine (hasDerivAt_tan hc).exp.congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise340 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => exp (log t)) (exp (log x)/x) x := by
  refine (hasDerivAt_log hx.ne').exp.congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise341 (x : ℝ) (h : 0 < 1-x) :
    HasDerivAt (fun t : ℝ => -exp (log (1-t))) (exp (log (1-x))/(1-x)) x := by
  refine (((hasDerivAt_id' x).const_sub 1).log h.ne').exp.neg.congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise342 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t*(log t-1)) (log x) x := logPrimitive x hx.ne'

theorem exercise343 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^3*(9*(log t)^2-6*log t+2)/27) (x^2*(log x)^2) x := by
  refine ((((hasDerivAt_id' x).pow 3).mul ((((((hasDerivAt_log hx.ne').pow 2).const_mul 9).sub ((hasDerivAt_log hx.ne').const_mul 6))).add_const 2)).div_const 27).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise344 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(log t+1)/t) (log x/x^2) x := by
  refine (((hasDerivAt_log hx.ne').add_const 1).neg.div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise345 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 2*√t*(log t-2)) (log x/√x) x := by
  refine ((((hasDerivAt_id' x).sqrt hx.ne').const_mul 2).mul ((hasDerivAt_log hx.ne').sub_const 2)).congr_deriv ?_
  field_simp
  <;> nlinarith [sq_sqrt hx.le]

theorem exercise346 (x : ℝ) : (∫ t in (1:ℝ)..exp x, 1/t)=x := by
  rw [integral_one_div_of_pos one_pos (exp_pos x),div_one,log_exp]

theorem exercise347 (x : ℝ) (hx : 0 < x) : (∫ t in (0:ℝ)..log x, exp t)=x-1 := by
  rw [integral_exp,exp_log hx,exp_zero]

theorem exercise348 (x : ℝ) (h : cos (2*x) ≠ 0) :
    HasDerivAt (fun t : ℝ => -log (cos (2*t))/2) (tan (2*x)) x := by
  refine ((((hasDerivAt_id' x).const_mul 2).cos.log h).neg.div_const 2).congr_deriv ?_
  rw [tan_eq_sin_div_cos]; ring

theorem exercise349 (x : ℝ) (h : sin (3*x)+cos (3*x) ≠ 0) :
    HasDerivAt (fun t : ℝ => -log (sin (3*t)+cos (3*t))/3) ((sin (3*x)-cos (3*x))/(sin (3*x)+cos (3*x))) x := by
  refine (((((hasDerivAt_id' x).const_mul 3).sin.add ((hasDerivAt_id' x).const_mul 3).cos).log h).neg.div_const 3).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise350 (x : ℝ) (h : cos (x^2) ≠ 0) :
    HasDerivAt (fun t : ℝ => -log (cos (t^2))/2) (x*sin (x^2)/cos (x^2)) x := by
  refine ((((hasDerivAt_id' x).pow 2).cos.log h).neg.div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

def cosecantPrimitive (t : ℝ) := log (sin t)-log (1+cos t)

theorem cosecantRate (u : ℝ) (p : sin u ≠ 0) : HasDerivAt cosecantPrimitive (1/sin u) u := by
  have hc : 1+cos u ≠ 0 := by
    intro e
    have q := sin_sq_add_cos_sq u
    rw [show cos u = -1 by linarith] at q
    nlinarith [sq_pos_of_ne_zero p]
  refine (((hasDerivAt_sin u).log p).sub
    (((hasDerivAt_cos u).const_add 1).log hc)).congr_deriv ?_
  field_simp
  nlinarith [sin_sq_add_cos_sq u]

theorem exercise351 (x : ℝ) (hs : sin (x^2) ≠ 0) :
    HasDerivAt (fun t : ℝ => cosecantPrimitive (t^2)/2) (x/sin (x^2)) x := by
  refine (((cosecantRate _ hs).comp x ((hasDerivAt_id' x).pow 2)).div_const 2).congr_deriv ?_
  norm_num <;> ring

theorem exercise352 (x : ℝ) (hc : 0 < cos x) :
    HasDerivAt (fun t => -((log (cos t))^2)/2) (log (cos x)*tan x) x := exercise335 x hc

theorem exercise353 (x : ℝ) (hs : 0 < sin x) :
    HasDerivAt (fun t : ℝ => -((log (1/sin t))^2)/2) (log (1/sin x)*(cos x/sin x)) x := by
  refine (((((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_sin x) hs.ne').log (one_div_ne_zero hs.ne')).pow 2).neg.div_const 2).congr_deriv ?_
  norm_num [Pi.div_apply] <;> field_simp <;> ring

theorem exercise354 (x : ℝ) :
    HasDerivAt (fun t : ℝ => log (exp t+exp (-t))) ((exp x-exp (-x))/(exp x+exp (-x))) x := by
  refine (((hasDerivAt_exp x).add (hasDerivAt_id' x).neg.exp).log
    (by positivity : exp x + exp (-x) ≠ 0)).congr_deriv ?_
  simp only [Pi.add_apply,Pi.neg_apply]; ring

theorem exercise355 :
    (∫ x in (1:ℝ)..2, (1+2*x+x^2)/(3*x+3*x^2+x^3))=(log 26-log 7)/3 := by
  refine (integrate (fun x => log (3*x+3*x^2+x^3)/3) (by norm_num : (1:ℝ) ≤ 2) ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    have d := hasDerivAt_id' x
    have h := ((d.const_mul 3).add ((d.pow 2).const_mul 3)).add (d.pow 3)
    refine ((h.log (by positivity : 3*x+3*x^2+x^3 ≠ 0)).div_const 3).congr_deriv ?_
    norm_num [Pi.add_apply,Pi.pow_apply] <;> ring
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    fun_prop (disch := positivity)
  · norm_num <;> ring

theorem exercise356 : (∫ x in (0:ℝ)..π/4, tan x) = -log (√2/2) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (π/4)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩
  refine (integrate (fun x => -log (cos x)) (by positivity : (0:ℝ) ≤ π/4)
    (fun x hx => exercise332 x (p x hx).ne') ?_).trans ?_
  · exact fun x hx => (hasDerivAt_tan (p x hx).ne').continuousAt
  · rw [cos_pi_div_four,cos_zero,log_one]; ring

theorem exercise357 :
    (∫ x in (0:ℝ)..π/3, (sin x-cos x)/(sin x+cos x)) = -log (√3/2+1/2) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (π/3)) : 0 < sin x+cos x :=
    add_pos_of_nonneg_of_pos (sin_nonneg_of_mem_Icc ⟨hx.1,by linarith [hx.2,pi_pos]⟩)
      (cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩)
  refine (integrate (fun x => -log (sin x+cos x)) (by positivity : (0:ℝ) ≤ π/3)
    ?_ ?_).trans ?_
  · intro x hx
    refine (((hasDerivAt_sin x).add (hasDerivAt_cos x)).log (p x hx).ne').neg.congr_deriv ?_
    simp only [Pi.add_apply]; ring
  · intro x hx
    exact (continuous_sin.sub continuous_cos).continuousAt.div
      (continuous_sin.add continuous_cos).continuousAt (p x hx).ne'
  · rw [sin_pi_div_three,cos_pi_div_three,sin_zero,cos_zero,zero_add,log_one]; ring

theorem exercise358 :
    (∫ x in π/6..π/2, 1/sin x) = log (1+√3/2)-log (1/2) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (π/6) (π/2)) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos,hx.1]) (by linarith [pi_pos,hx.2])
  refine (integrate cosecantPrimitive (by linarith [pi_pos] : π/6 ≤ π/2)
    (fun x hx => cosecantRate x (p x hx).ne')
    (fun x hx => continuousAt_const.div continuous_sin.continuousAt (p x hx).ne')).trans ?_
  unfold cosecantPrimitive
  rw [sin_pi_div_two,cos_pi_div_two,sin_pi_div_six,cos_pi_div_six,add_zero,log_one]
  ring

theorem exercise359 :
    (∫ x in π/4..π/3, cos x/sin x) = log (√3/2)-log (√2/2) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (π/4) (π/3)) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos,hx.1]) (by linarith [pi_pos,hx.2])
  refine (integrate (fun x => log (sin x)) (by linarith [pi_pos] : π/4 ≤ π/3)
    (fun x hx => (hasDerivAt_sin x).log (p x hx).ne')
    (fun x hx => continuous_cos.continuousAt.div continuous_sin.continuousAt (p x hx).ne')).trans ?_
  rw [sin_pi_div_three,sin_pi_div_four]

theorem exercise360 (x : ℝ) (h : x-100 ≠ 0) :
    HasDerivAt (fun t : ℝ => t+100*log (t-100)) (x/(x-100)) x := by
  refine ((hasDerivAt_id' x).add ((((hasDerivAt_id' x).sub_const 100).log h).const_mul 100)).congr_deriv ?_
  field_simp <;> ring

theorem exercise361 (x : ℝ) (h : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => t-2*log (t+1)) ((x-1)/(x+1)) x := by
  refine ((hasDerivAt_id' x).sub ((((hasDerivAt_id' x).add_const 1).log h).const_mul 2)).congr_deriv ?_
  field_simp <;> ring

theorem exercise362 (x : ℝ) (h : 3*x-x^3 ≠ 0) :
    HasDerivAt (fun t : ℝ => log (3*t-t^3)/3) ((1-x^2)/(3*x-x^3)) x := by
  refine (((((hasDerivAt_id' x).const_mul 3).sub ((hasDerivAt_id' x).pow 3)).log h).div_const 3).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise363 (x : ℝ) (h : sin x-cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => log (sin t-cos t)) ((sin x+cos x)/(sin x-cos x)) x := by
  refine (((hasDerivAt_sin x).sub (hasDerivAt_cos x)).log h).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise364 (x : ℝ) (h : 0 < 1-exp (2*x)) :
    HasDerivAt (fun t : ℝ => -((√(1-exp (2*t)))^3)/3) (exp (2*x)*√(1-exp (2*x))) x := by
  refine (((((((hasDerivAt_id' x).const_mul 2).exp.const_sub 1).sqrt h.ne').pow 3)).neg.div_const 3).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise365 (x : ℝ) (hx : 0 < x) (h : 0 < 1-(log x)^2) :
    HasDerivAt (fun t : ℝ => -((√(1-(log t)^2))^3)/3) (log x*√(1-(log x)^2)/x) x := by
  refine ((((((hasDerivAt_log hx.ne').pow 2).const_sub 1).sqrt h.ne').pow 3).neg.div_const 3).congr_deriv ?_
  norm_num <;> field_simp <;> ring

/-! ### Right endpoint estimates

The finite sums are exact real expressions. A mean-value argument
on each grid cell proves the direction of the approximation. -/

def rightSum (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, f (a+(k+1:ℝ)*d)*d

theorem upperRight (f F : ℝ → ℝ) (a d : ℝ) (n : ℕ) (hd : 0 < d)
    (df : ∀ x ∈ Set.Icc a (a+n*d), HasDerivAt F (f x) x)
    (m : MonotoneOn f (Set.Icc a (a+n*d))) :
    F (a+n*d)-F a ≤ rightSum f a d n := by
  induction n with
  | zero => simp [rightSum]
  | succ n ih =>
    rw [Nat.cast_succ] at df m ⊢
    have low : a ≤ a+n*d := le_add_of_nonneg_right (by positivity)
    have high : a+n*d < a+(n+1:ℝ)*d := by linarith
    have sub : Set.Icc a (a+n*d) ⊆ Set.Icc a (a+(n+1:ℝ)*d) :=
      fun x hx => ⟨hx.1,hx.2.trans high.le⟩
    have h := ih (fun x hx => df x (sub hx)) (m.mono sub)
    have D (x : ℝ) (hx : x ∈ Set.Icc (a+n*d) (a+(n+1:ℝ)*d)) :=
      df x ⟨low.trans hx.1,hx.2⟩
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope F f high
      (fun x hx => (D x hx).continuousAt.continuousWithinAt)
      (fun x hx => D x ⟨hx.1.le,hx.2.le⟩)
    have b := m (show c ∈ Set.Icc a (a+(n+1:ℝ)*d) from ⟨low.trans hc.1.le,hc.2.le⟩)
      ⟨low.trans high.le,le_rfl⟩ hc.2.le
    rw [show a+(n+1:ℝ)*d-(a+n*d)=d by ring] at e
    unfold rightSum at h ⊢
    rw [Finset.sum_range_succ]
    linarith [(eq_div_iff hd.ne').mp e,mul_le_mul_of_nonneg_right b hd.le]

theorem lowerRight (f F : ℝ → ℝ) (a d : ℝ) (n : ℕ) (hd : 0 < d)
    (df : ∀ x ∈ Set.Icc a (a+n*d), HasDerivAt F (f x) x)
    (m : AntitoneOn f (Set.Icc a (a+n*d))) :
    rightSum f a d n ≤ F (a+n*d)-F a := by
  have h := upperRight (fun x => -f x) (fun x => -F x) a d n hd
    (fun x hx => (df x hx).neg) (fun _ hx _ hy h => neg_le_neg (m hx hy h))
  simp only [rightSum,neg_mul,Finset.sum_neg_distrib] at h ⊢
  linarith

theorem exercise366 :
    (∫ x in (0:ℝ)..1, exp x)=exp 1-1 ∧ exp 1-1 ≤ rightSum exp 0 (1/50) 50 := by
  refine ⟨by rw [integral_exp,exp_zero],?_⟩
  have h := upperRight exp exp 0 (1/50) 50 (by norm_num)
    (fun x _ => hasDerivAt_exp x) (fun _ _ _ _ h => exp_le_exp.mpr h)
  norm_num at h
  linarith

theorem exercise367 :
    (∫ x in (0:ℝ)..1, exp (-x))=1-exp (-1) ∧
    rightSum (fun x => exp (-x)) 0 (1/50) 50 ≤ 1-exp (-1) := by
  constructor
  · rw [integrateGlobal (f:=fun x => exp (-x)) _ 0 1 example37 (by fun_prop)]
    norm_num <;> ring
  · have h := lowerRight (fun x => exp (-x)) (fun x => -exp (-x)) 0 (1/50) 50
      (by norm_num) (fun x _ => example37 x) (fun _ _ _ _ h => exp_le_exp.mpr (neg_le_neg h))
    norm_num at h ⊢
    linarith

theorem exercise368 :
    (∫ x in (1:ℝ)..2, log x)=2*log 2-1 ∧
    2*log 2-1 ≤ rightSum log 1 (1/50) 50 := by
  refine ⟨by rw [integral_log,log_one]; ring,?_⟩
  have h := upperRight log (fun x => x*(log x-1)) 1 (1/50) 50 (by norm_num)
    (fun x hx => logPrimitive x (by linarith [hx.1]))
    (fun x hx y _ h => log_le_log (by linarith [hx.1]) h)
  norm_num at h ⊢
  linarith

def rationalRate (x : ℝ) := (x+1)/(x^2+2*x+6)

theorem exercise369 :
    (∫ x in (0:ℝ)..1, rationalRate x)=(log 9-log 6)/2 ∧
    (log 9-log 6)/2 ≤ rightSum rationalRate 0 (1/50) 50 := by
  have p (x : ℝ) : 0 < x^2+2*x+6 := by nlinarith [sq_nonneg (x+1)]
  have d (x : ℝ) : HasDerivAt (fun t => log (t^2+2*t+6)/2) (rationalRate x) x := by
    have i := hasDerivAt_id' x
    refine (((((i.pow 2).add (i.const_mul 2)).add_const 6).log (p x).ne').div_const 2).congr_deriv ?_
    unfold rationalRate
    norm_num <;> ring
  have m : MonotoneOn rationalRate (Set.Icc (0:ℝ) 1) := by
    intro x hx y hy h
    unfold rationalRate
    rw [div_le_div_iff₀ (p x) (p y)]
    have b : 0 ≤ 5-(x+1)*(y+1) := by
      nlinarith [hx.1,hx.2,hy.1,hy.2,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) b]
  constructor
  · rw [integrateGlobal (f:=rationalRate) _ 0 1 d
      (by unfold rationalRate; fun_prop (disch := intro x; exact (p x).ne'))]
    norm_num <;> ring
  · have h := upperRight rationalRate _ 0 (1/50) 50 (by norm_num) (fun x _ => d x)
      (by norm_num; exact m)
    norm_num at h ⊢
    linarith

theorem exercise370 :
    (∫ x in (-1:ℝ)..0, (2:ℝ)^x)=1/(2*log 2) ∧
    1/(2*log 2) ≤ rightSum (fun x => (2:ℝ)^x) (-1) (1/50) 50 := by
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  have e : (2:ℝ)^(-1:ℝ)=1/2 := by rw [Real.rpow_neg (by norm_num),Real.rpow_one,one_div]
  have z : (2:ℝ)^(0:ℝ)/log 2-(2:ℝ)^(-1:ℝ)/log 2=1/(2*log 2) := by
    rw [e,rpow_zero]; ring
  constructor
  · rw [integrateGlobal (f:=fun x => (2:ℝ)^x) _ (-1) 0 exercise322
      (by fun_prop (disch := norm_num))]
    exact z
  · have h := upperRight (fun x => (2:ℝ)^x) _ (-1) (1/50) 50 (by norm_num)
      (fun x _ => exercise322 x) (fun _ _ _ _ h => rpow_le_rpow_of_exponent_le (by norm_num) h)
    rw [show (-1:ℝ)+(50:ℕ)*(1/50)=0 by norm_num,z] at h
    exact h

theorem exercise371 :
    (∫ x in (0:ℝ)..1, -((2:ℝ)^(-x)))= -(1/(2*log 2)) ∧
    -(1/(2*log 2)) ≤ rightSum (fun x => -((2:ℝ)^(-x))) 0 (1/50) 50 := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => (2:ℝ)^(-t)/log 2) (-((2:ℝ)^(-x))) x :=
    ((exercise322 (-x)).comp x (hasDerivAt_id' x).neg).congr_deriv (by ring)
  have e : (2:ℝ)^(-1:ℝ)=1/2 := by rw [Real.rpow_neg (by norm_num),Real.rpow_one,one_div]
  have z : (2:ℝ)^(-1:ℝ)/log 2-(2:ℝ)^(-(0:ℝ))/log 2= -(1/(2*log 2)) := by
    rw [e,neg_zero,rpow_zero]; ring
  constructor
  · rw [integrateGlobal (f:=fun x => -((2:ℝ)^(-x))) _ 0 1 d (by fun_prop (disch := norm_num))]
    exact z
  · have h := upperRight (fun x => -((2:ℝ)^(-x))) _ 0 (1/50) 50 (by norm_num)
      (fun x _ => d x) (fun _ _ _ _ h => neg_le_neg
        (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)))
    rw [show (0:ℝ)+(50:ℕ)*(1/50)=1 by norm_num,z] at h
    exact h

theorem logArea (b a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    (∫ x in a..c, logb b x/x) = ((log c)^2-(log a)^2)/(2*log b) := by
  refine (integrate (fun x => (log x)^2/2/log b) hac ?_ ?_).trans ?_
  · intro x hx
    refine ((exercise328 x (ha.trans_le hx.1)).div_const (log b)).congr_deriv ?_
    unfold logb; ring
  · intro x hx
    have p := ha.trans_le hx.1
    unfold logb
    exact (((continuousAt_log p.ne').div_const (log b)).div continuousAt_id p.ne')
  · ring

theorem exercise372 : (∫ x in (10:ℝ)..100, logb 10 x/x) = 3*log 10/2 := by
  rw [logArea 10 10 100 (by norm_num) (by norm_num),
    show (100:ℝ)=10^2 by norm_num,Real.log_pow]
  have p := log_pos (show (1:ℝ)<10 by norm_num)
  norm_num <;> field_simp <;> ring

theorem exercise373 : (∫ x in (32:ℝ)..64, logb 2 x/x) = 11*log 2/2 := by
  rw [logArea 2 32 64 (by norm_num) (by norm_num),
    show (64:ℝ)=2^6 by norm_num,show (32:ℝ)=2^5 by norm_num,Real.log_pow,Real.log_pow]
  have p := log_pos (show (1:ℝ)<2 by norm_num)
  norm_num <;> field_simp <;> ring

theorem decayArea (a b : ℝ) : (∫ x in a..b, (2:ℝ)^(-x)) =
    ((2:ℝ)^(-a)-(2:ℝ)^(-b))/log 2 := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => -((2:ℝ)^(-t)/log 2)) ((2:ℝ)^(-x)) x :=
    ((exercise322 (-x)).comp x (hasDerivAt_id' x).neg).neg.congr_deriv (by ring)
  rw [integrateGlobal (f:=fun x => (2:ℝ)^(-x)) _ a b d (by fun_prop (disch := norm_num))]
  ring

theorem exercise374 : (∫ x in (1:ℝ)..2, (2:ℝ)^(-x))=1/(4*log 2) := by
  rw [decayArea,rpow_neg (by norm_num),rpow_neg (by norm_num)]
  norm_num <;> ring

theorem exercise375 : (∫ x in (3:ℝ)..4, (2:ℝ)^(-x))=1/(16*log 2) := by
  rw [decayArea,rpow_neg (by norm_num),rpow_neg (by norm_num)]
  norm_num <;> ring

theorem gaussianArea (a b : ℝ) : (∫ x in a..b, x*exp (-(x^2))) =
    (exp (-(a^2))-exp (-(b^2)))/2 := by
  rw [integrateGlobal (f:=fun x => x*exp (-(x^2))) _ a b exercise336 (by fun_prop)]
  ring

theorem exercise376 : (∫ x in (0:ℝ)..5, x*exp (-(x^2))) = (1-exp (-25))/2 := by
  rw [gaussianArea]; norm_num

theorem exercise377 (N : ℝ) :
    (∫ x in N..N+10, x*exp (-(x^2))) ≤ 0.01 ↔ exp (-(N^2))-exp (-((N+10)^2)) ≤ 0.02 := by
  rw [gaussianArea]; constructor <;> intro h <;> linarith

/-- A sufficient real threshold; the second exponential makes the
actual least threshold slightly smaller. -/
theorem exercise377Bound (N : ℝ) (h : log 50 ≤ N^2) :
    (∫ x in N..N+10, x*exp (-(x^2))) ≤ 0.01 := by
  rw [exercise377,exp_neg]
  have e : 50 ≤ exp (N^2) := by
    simpa [exp_log (by norm_num : (0:ℝ)<50)] using exp_le_exp.mpr h
  have b : (exp (N^2))⁻¹ ≤ 0.02 := by
    rw [← one_div,div_le_iff₀ (exp_pos _)]; linarith
  linarith [exp_pos (-((N+10)^2))]

/-- The printed bounds 0 and 5 do not depend on N. -/
theorem exercise378 :
    Tendsto (fun _ : ℝ => ∫ x in (0:ℝ)..5, x*exp (-(x^2))) atTop (𝓝 ((1-exp (-25))/2)) := by
  simp only [exercise376]
  exact tendsto_const_nhds

theorem exercise378Moving :
    Tendsto (fun N : ℝ => ∫ x in N..N+10, x*exp (-(x^2))) atTop (𝓝 0) := by
  have a : Tendsto (fun N : ℝ => N^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (1:ℝ)] with x hx h1
    nlinarith
  have d : Tendsto (fun N : ℝ => (N+10)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (1:ℝ)] with x hx h1
    nlinarith
  simp only [gaussianArea]
  have neg (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
      Tendsto (fun t => -(g t)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [hg.eventually (eventually_ge_atTop (-b))] with t ht
    have bnd : -b ≤ g t := ht
    linarith
  simpa [Function.comp_def] using! ((tendsto_exp_atBot.comp (neg _ a)).sub
    (tendsto_exp_atBot.comp (neg _ d))).div_const 2

theorem exercise379 (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) :
    (∫ x in a..b, 1/x) = ∫ x in (1/b)..(1/a), 1/x := by
  have hp := ha.trans_le hb
  rw [integral_one_div_of_pos ha hp,integral_one_div_of_pos (by positivity) (by positivity)]
  simp [div_eq_mul_inv,mul_comm]

theorem exercise380 {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : 0 < f x) :
    HasDerivAt (fun t => f t ^ g t) (f x ^ g x*(b*log (f x)+g x*(a/f x))) x := by
  have d := (hg.mul (hf.log h.ne')).exp
  have e : exp (g x*log (f x)) = f x ^ g x := by rw [mul_comm,← rpow_def_of_pos h]
  simp only [Pi.mul_apply,e] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with t ht
  rw [rpow_def_of_pos ht,mul_comm (log (f t))]

theorem exercise381 : (∫ x in (2:ℝ)..3, x^x*(1+log x))=23 := by
  refine (integrate (fun x : ℝ => x^x) (by norm_num : (2:ℝ) ≤ 3) ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    refine (exercise380 (hasDerivAt_id' x) (hasDerivAt_id' x) p).congr_deriv ?_
    field_simp <;> ring
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    exact (continuousAt_id.rpow continuousAt_id (Or.inl p.ne')).mul
      (continuousAt_const.add (continuousAt_log p.ne'))
  · norm_num

theorem exercise382 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ x in a*c..b*c, 1/x) = ∫ x in a..b, 1/x := by
  rw [integral_one_div_of_pos (by positivity) (by positivity),
    integral_one_div_of_pos ha hb,mul_div_mul_right _ _ hc.ne']

def integralLog (x : ℝ) := ∫ t in (1:ℝ)..x, 1/t

theorem integralLogEq {x : ℝ} (p : 0 < x) : integralLog x = log x := by
  unfold integralLog
  rw [integral_one_div_of_pos one_pos p,div_one]

theorem exercise383 (x : ℝ) (p : 0 < x) : integralLog (1/x) = -integralLog x := by
  unfold integralLog
  have e := exercise382 1 (1/x) x one_pos (by positivity) p
  rw [one_mul,one_div_mul_cancel p.ne',intervalIntegral.integral_symm] at e
  exact e.symm

theorem exercise384 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    integralLog (x*y) = integralLog x + integralLog y := by
  have i {a b : ℝ} (p : 0 < a) (q : 0 < b) :
      IntervalIntegrable (fun t => 1/t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have h := (lt_min p q).trans_le ht.1
    exact (continuousAt_const.div continuousAt_id h.ne').continuousWithinAt
  have e := exercise382 1 y x one_pos hy hx
  rw [one_mul,mul_comm y x] at e
  unfold integralLog
  rw [← intervalIntegral.integral_add_adjacent_intervals (i one_pos hx) (i hx (mul_pos hx hy)),e]

theorem exercise385 :
    StrictMonoOn integralLog (Set.Ioi 0) ∧ ∀ y : ℝ, ∃! x : ℝ, 0 < x ∧ integralLog x=y := by
  constructor
  · intro a ha b hb h
    rw [integralLogEq ha,integralLogEq hb]
    exact log_lt_log ha h
  · intro y
    refine ⟨exp y,⟨exp_pos _,by rw [integralLogEq (exp_pos y),log_exp]⟩,?_⟩
    rintro x ⟨p,h⟩
    rw [integralLogEq p] at h
    rw [← h,exp_log p]

theorem exercise386 (E : ℝ → ℝ) (h : ∀ t, 0 < E t ∧ integralLog (E t)=t) (a b : ℝ) :
    E (a+b)=E a*E b := by
  have p := (h a).1
  have q := (h b).1
  exact exercise385.1.injOn (h (a+b)).1 (mul_pos p q)
    (by rw [(h (a+b)).2,exercise384 _ _ p q,(h a).2,(h b).2])

theorem exercise387 (E : ℝ → ℝ) (h : ∀ t, 0 < E t ∧ integralLog (E t)=t) (x : ℝ) :
    HasDerivAt E (E x) x := by
  have eq : E = exp := by
    funext t
    obtain ⟨p,e⟩ := h t
    rw [integralLogEq p] at e
    exact (exp_log p).symm.trans (congrArg exp e)
  rw [eq]; exact hasDerivAt_exp x

/-- Pair the positive and negative half-periods before integrating. -/
theorem exercise388 (k : ℝ) (hk : 1 ≤ k) :
    |∫ t in (0:ℝ)..π, sin t/(t+2*π*k)-sin t/(t+2*π*k+π)| ≤
      1/(k*(2*k+1)*π) := by
  let a := 2*π*k
  have ka : 0 < k := by linarith
  have pa : 0 < a := by unfold a; positivity
  let f := fun t => sin t/(t+a)-sin t/(t+a+π)
  let g := fun t => sin t*(π/(a*(a+π)))
  have d (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) π) : 0 ≤ f t ∧ f t ≤ g t := by
    have p := ht.1
    have s := sin_nonneg_of_mem_Icc ht
    have e : f t = sin t*(π/((t+a)*(t+a+π))) := by
      unfold f; field_simp <;> ring
    rw [e]
    refine ⟨by positivity,mul_le_mul_of_nonneg_left ?_ s⟩
    exact div_le_div_of_nonneg_left pi_pos.le (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have i : IntervalIntegrable f volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le pi_pos.le]
    intro x hx
    have p := hx.1
    unfold f
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have ig : IntervalIntegrable g volume 0 π := (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  have l : 0 ≤ ∫ t in (0:ℝ)..π, f t := intervalIntegral.integral_nonneg pi_pos.le (fun x hx => (d x hx).1)
  have u := intervalIntegral.integral_mono_on pi_pos.le i ig (fun x hx => (d x hx).2)
  change |∫ t in (0:ℝ)..π, f t| ≤ _
  rw [abs_of_nonneg l]
  apply u.trans
  unfold g a
  rw [intervalIntegral.integral_mul_const,integral_sin,cos_zero,cos_pi]
  field_simp <;> nlinarith [pi_pos]

def normalDensity (m s x : ℝ) := 1/(s*√(2*π))*exp (-((x-m)^2)/(2*s^2))

/-- The two requested left sums, written on the reflected right grid. -/
theorem exercise389 (n : ℕ) (hn : n=10 ∨ n=100) :
    (∑ k ∈ Finset.range n, normalDensity 0 1 (-1+k*(2/(n:ℝ)))*(2/n)) =
    ∑ k ∈ Finset.range n, exp (-((1-k*(2/(n:ℝ)))^2)/2)/√(2*π)*(2/n) := by
  apply Finset.sum_congr rfl
  intro k _
  unfold normalDensity
  rw [show (-1+(k:ℝ)*(2/n)-0)^2=(1-k*(2/(n:ℝ)))^2 by ring]
  norm_num <;> ring_nf <;> simp

theorem exercise390 (n : ℕ) (hn : n=50 ∨ n=100) :
    rightSum (normalDensity 1 2) (-3) (8/n) n =
    ∑ k ∈ Finset.range n, exp (-((-4+(k+1:ℝ)*(8/n))^2)/8)/(2*√(2*π))*(8/n) := by
  apply Finset.sum_congr rfl
  intro k _
  unfold normalDensity
  rw [show -3+(k+1:ℝ)*(8/n)-1= -4+(k+1:ℝ)*(8/n) by ring]
  norm_num <;> ring_nf <;> simp

/-! ### 5.7 Inverse trigonometric primitives -/

theorem asinD {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (p : (f x)^2 < 1) :
    HasDerivAt (fun t => arcsin (f t)) (d/√(1-(f x)^2)) x := by
  refine ((hasDerivAt_arcsin (x:=f x) (by intro e; rw [e] at p; norm_num at p)
    (by intro e; rw [e] at p; norm_num at p)).comp x h).congr_deriv ?_
  ring

theorem acosD {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (p : (f x)^2 < 1) :
    HasDerivAt (fun t => arccos (f t)) (-(d/√(1-(f x)^2))) x :=
  (asinD h p).const_sub (π/2)

theorem arcsinArea {a b : ℝ} (ha : -1 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, 1/√(1-x^2))=arcsin b-arcsin a := by
  refine integratePositive arcsin ab continuous_arcsin.continuousOn ?_ (fun _ _ => by positivity)
  intro x hx
  exact hasDerivAt_arcsin (ha.trans_lt hx.1).ne' (hx.2.trans_le hb).ne

theorem example49 : (∫ x in (0:ℝ)..1, 1/√(1-x^2))=π/2 := by
  rw [arcsinArea (by norm_num) (by norm_num) le_rfl,arcsin_one,arcsin_zero,sub_zero]

theorem scaledSine (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (p : (b*x)^2 < a^2) :
    HasDerivAt (fun t => arcsin (b*t/a)/b) (1/√(a^2-(b*x)^2)) x := by
  have q : (b*x/a)^2 < 1 := by rw [div_pow,div_lt_iff₀ (by positivity)]; linarith
  have h := asinD (((hasDerivAt_id' x).const_mul b).div_const a) q
  refine (h.div_const b).congr_deriv ?_
  rw [show 1-(b*x/a)^2=(a^2-(b*x)^2)/a^2 by field_simp <;> ring,
    sqrt_div (sub_nonneg.mpr p.le),sqrt_sq ha.le]
  have s := sqrt_pos.2 (sub_pos.mpr p)
  field_simp

theorem checkpoint40 (x : ℝ) (h : 16*x^2 < 1) :
    HasDerivAt (fun t => arcsin (4*t)/4) (1/√(1-16*x^2)) x := by
  simpa [mul_pow,show (4:ℝ)^2=16 by norm_num] using!
    scaledSine 1 4 x (by norm_num) (by norm_num) (by nlinarith)

theorem example50 (x : ℝ) (h : 9*x^2 < 4) :
    HasDerivAt (fun t => arcsin (3*t/2)/3) (1/√(4-9*x^2)) x := by
  simpa [mul_pow,show (3:ℝ)^2=9 by norm_num,show (2:ℝ)^2=4 by norm_num] using!
    scaledSine 2 3 x (by norm_num) (by norm_num) (by nlinarith)

theorem checkpoint41 (x : ℝ) (h : x^2 < 9) :
    HasDerivAt (fun t => arcsin (t/3)) (1/√(9-x^2)) x := by
  simpa [show (3:ℝ)^2=9 by norm_num] using!
    scaledSine 3 1 x (by norm_num) (by norm_num) (by nlinarith)

theorem example51 : (∫ x in (0:ℝ)..√3/2, 1/√(1-x^2))=π/3 := by
  have h : (√3)^2=3 := sq_sqrt (by norm_num)
  rw [arcsinArea (by norm_num) (by positivity) (by nlinarith),arcsin_zero,sub_zero,
    ← sin_pi_div_three,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

theorem scaledTangent (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun t => arctan (b*t/a)/(a*b)) (1/(a^2+(b*x)^2)) x := by
  have d := (((hasDerivAt_id' x).const_mul b).div_const a).arctan
  refine (d.div_const (a*b)).congr_deriv ?_
  field_simp <;> ring

theorem example52 (x : ℝ) :
    HasDerivAt (fun t => arctan (2*t)/2) (1/(1+4*x^2)) x := by
  have h := scaledTangent 1 2 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem checkpoint42 (x : ℝ) :
    HasDerivAt (fun t => arctan (2*t/5)/10) (1/(25+4*x^2)) x := by
  have h := scaledTangent 5 2 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem example53 (x : ℝ) :
    HasDerivAt (fun t => arctan (t/3)/3) (1/(9+x^2)) x := by
  have h := scaledTangent 3 1 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem checkpoint43 (x : ℝ) :
    HasDerivAt (fun t => arctan (t/4)/4) (1/(16+x^2)) x := by
  have h := scaledTangent 4 1 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem checkpoint44Rate (x : ℝ) :
    HasDerivAt (fun t => arctan (t/2)/2) (1/(4+x^2)) x := by
  have h := scaledTangent 2 1 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem exercise400 (x : ℝ) :
    HasDerivAt (fun t => arctan (4*t/5)/20) (1/(25+16*x^2)) x := by
  have h := scaledTangent 5 4 x (by norm_num) (by norm_num)
  norm_num [mul_pow] at h ⊢
  exact h

theorem example54 : (∫ x in √3/3..√3, 1/(1+x^2))=π/6 := by
  have p : 0 < √3 := by positivity
  have e : √3/3=(√3)⁻¹ := by
    field_simp
    exact sq_sqrt (by norm_num)
  rw [integral_one_div_one_add_sq,e,arctan_sqrt_three,arctan_inv_sqrt_three]
  ring

theorem checkpoint44 : (∫ x in (0:ℝ)..2, 1/(4+x^2))=π/8 := by
  rw [integrateGlobal (f:=fun x => 1/(4+x^2)) _ 0 2 checkpoint44Rate
    (by fun_prop (disch := intro x; positivity))]
  norm_num [arctan_one] <;> ring

theorem exercise391 : (∫ x in (0:ℝ)..√3/2, 1/√(1-x^2))=π/3 := example51

theorem exercise392 : (∫ x in (-1/2:ℝ)..1/2, 1/√(1-x^2))=π/3 := by
  have e : arcsin (1/2)=π/6 := by
    rw [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [arcsinArea (by norm_num) (by norm_num) (by norm_num),neg_div,arcsin_neg,e]
  ring

theorem exercise393 : (∫ x in √3..1, 1/(1+x^2))= -π/12 := by
  rw [integral_one_div_one_add_sq,arctan_one,arctan_sqrt_three]; ring

theorem exercise394 : (∫ x in (1/√3)..√3, 1/(1+x^2))=π/6 := by
  rw [integral_one_div_one_add_sq,one_div,arctan_inv_sqrt_three,arctan_sqrt_three]; ring

theorem secantD (a x : ℝ) (ha : 0 < a) (h : a^2 < x^2) :
    HasDerivAt (fun t => arccos (a/t)) (a/(|x| * √(x^2-a^2))) x := by
  have p : x ≠ 0 := by intro e; rw [e] at h; nlinarith
  have q : (a/x)^2 < 1 := by rw [div_pow,div_lt_iff₀ (by positivity)]; linarith
  refine (acosD ((hasDerivAt_const x a).div (hasDerivAt_id' x) p) q).congr_deriv ?_
  simp only [Pi.div_apply]
  rw [show 1-(a/x)^2=(x^2-a^2)/x^2 by field_simp <;> ring,
    sqrt_div (sub_nonneg.mpr h.le),sqrt_sq_eq_abs]
  have s := sqrt_pos.2 (sub_pos.mpr h)
  have r := abs_pos.mpr p
  field_simp
  <;> nlinarith [sq_abs x,congrArg (fun z : ℝ => a*z) (sq_abs x)]

theorem secantArea (a b : ℝ) (p : 0 < a) (h : a ≤ b) :
    (∫ x in a..b, 1/(|x| * √(x^2-a^2)))=arccos (a/b)/a := by
  refine (integratePositive (fun t => arccos (a/t)/a) h ?_ ?_ (fun _ _ => by positivity)).trans ?_
  · intro x hx
    have q := p.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    refine ((secantD a x p (by nlinarith [hx.1])).div_const a).congr_deriv ?_
    have q := p.trans hx.1
    have r : 0 < x^2-a^2 := by nlinarith [hx.1]
    field_simp
  · rw [div_self p.ne',arccos_one,zero_div,sub_zero]

theorem exercise395 : (∫ x in (1:ℝ)..√2, 1/(|x| * √(x^2-1)))=π/4 := by
  have q : (√2)^2=2 := sq_sqrt (by norm_num)
  have p := sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have e : 1/√2=√2/2 := by field_simp; linarith
  have d := secantArea 1 (√2) one_pos (by nlinarith)
  rw [one_pow,div_one,e,← cos_pi_div_four,arccos_cos (by positivity) (by linarith [pi_pos])] at d
  exact d

theorem exercise396 : (∫ x in (1:ℝ)..(2/√3), 1/(|x| * √(x^2-1)))=π/6 := by
  have q : (√3)^2=3 := sq_sqrt (by norm_num)
  have p := sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  have e : 1/(2/√3)=√3/2 := by field_simp
  have d := secantArea 1 (2/√3) one_pos (by rw [le_div_iff₀ p]; nlinarith)
  rw [one_pow,div_one,e,← cos_pi_div_six,arccos_cos (by positivity) (by linarith [pi_pos])] at d
  exact d

theorem exercise397 (x : ℝ) (h : x^2 < 9) :
    HasDerivAt (fun t => arcsin (t/3)) (1/√(9-x^2)) x := checkpoint41 x h

theorem exercise398 (x : ℝ) (h : 16*x^2 < 1) :
    HasDerivAt (fun t => arcsin (4*t)/4) (1/√(1-16*x^2)) x := checkpoint40 x h

theorem exercise399 (x : ℝ) :
    HasDerivAt (fun t => arctan (t/3)/3) (1/(9+x^2)) x := example53 x

theorem exercise401 (x : ℝ) (h : 9 < x^2) :
    HasDerivAt (fun t => arccos (3/t)/3) (1/(|x| * √(x^2-9))) x := by
  refine ((secantD 3 x (by norm_num) (by nlinarith)).div_const 3).congr_deriv ?_
  norm_num <;> ring

theorem exercise402 (x : ℝ) (h : 4 < x^2) :
    HasDerivAt (fun t => arccos (2/t)/4) (1/(|x| * √(4*x^2-16))) x := by
  refine ((secantD 2 x (by norm_num) (by nlinarith)).div_const 4).congr_deriv ?_
  rw [show 4*x^2-16=2^2*(x^2-2^2) by ring,sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  ring

theorem exercise403 (x : ℝ) :
    -arccos x+π/2=arcsin x ∧ arccos x ≠ -arcsin x := by
  rw [arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith [pi_pos]

theorem exercise404 (x : ℝ) :
    arccos (1/x)+arcsin (1/x)=π/2 ∧ arccos (1/x) ≠ -arcsin (1/x) := by
  rw [arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith [pi_pos]

theorem exercise405 (x : ℝ) (h : 1 < x) : 1-x^2 < 0 := by nlinarith

theorem exercise406 (x : ℝ) (h : x ∈ Set.Ioo (-1:ℝ) 1) : x^2-1 < 0 := by
  nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

/-! ### Calibrating primitives at the left endpoint -/

theorem exercise407 (x : ℝ) (hx : x ∈ Set.Icc (-3:ℝ) 3) :
    (∫ t in (-3:ℝ)..x, 1/√(9-t^2))=arcsin (x/3)+π/2 := by
  refine (integratePositive (fun t => arcsin (t/3)) hx.1 (by fun_prop)
    (fun t ht => exercise397 t (by
      nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr (ht.2.trans_le hx.2))]))
    (fun _ _ => by positivity)).trans ?_
  rw [show (-3:ℝ)/3= -1 by norm_num,arcsin_neg_one]; ring

theorem exercise408 (x : ℝ) :
    (∫ t in (-6:ℝ)..x, 9/(9+t^2))=3*arctan (x/3)+3*arctan 2 := by
  have d (t : ℝ) : HasDerivAt (fun s => 3*arctan (s/3)) (9/(9+t^2)) t := by
    refine ((((hasDerivAt_id' t).div_const 3).arctan).const_mul 3).congr_deriv ?_
    field_simp <;> ring
  rw [integrateGlobal (f:=fun t => 9/(9+t^2)) _ (-6) x d (by fun_prop (disch := intro x; positivity))]
  rw [show (-6:ℝ)/3= -2 by norm_num,arctan_neg]; ring

theorem exercise409 (x : ℝ) :
    (∫ t in (-6:ℝ)..x, cos t/(4+(sin t)^2)) =
      arctan (sin x/2)/2+arctan (sin 6/2)/2 := by
  have d (t : ℝ) := (checkpoint44Rate (sin t)).comp t (hasDerivAt_sin t)
  refine (integrateGlobal (f:=fun t => cos t/(4+(sin t)^2))
    (fun t => arctan (sin t/2)/2) (-6) x (fun t => (d t).congr_deriv (by ring))
    (by fun_prop (disch := intro x; positivity))).trans ?_
  rw [sin_neg,neg_div,arctan_neg]; ring

theorem doubleExp (x : ℝ) : exp (2*x)=(exp x)^2 := by
  rw [two_mul,exp_add,pow_two]

theorem exercise424 (x : ℝ) :
    HasDerivAt (fun t => arctan (exp t)) (exp x/(1+exp (2*x))) x := by
  refine (hasDerivAt_exp x).arctan.congr_deriv ?_
  rw [doubleExp]; ring

theorem exercise410 (x : ℝ) :
    (∫ t in (-6:ℝ)..x, exp t/(1+exp (2*t)))=arctan (exp x)-arctan (exp (-6)) :=
  integrateGlobal _ _ _ exercise424 (by fun_prop (disch := intro x; positivity))

theorem unitAsin (x : ℝ) (h : x^2 < 1) :
    HasDerivAt arcsin (1/√(1-x^2)) x := asinD (hasDerivAt_id' x) h

theorem exercise411 (x : ℝ) (h : x^2 < 1) :
    HasDerivAt (fun t : ℝ => (arcsin t)^2/2) (arcsin x/√(1-x^2)) x := by
  refine (((unitAsin x h).pow 2).div_const 2).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise412 (x : ℝ) (h : x^2 < 1) (p : arcsin x ≠ 0) :
    HasDerivAt (fun t : ℝ => log (arcsin t)) (1/(arcsin x*√(1-x^2))) x := by
  refine ((unitAsin x h).log p).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise413 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan (2*t))^2/4) (arctan (2*x)/(1+4*x^2)) x := by
  refine (((((hasDerivAt_id' x).const_mul 2).arctan).pow 2).div_const 4).congr_deriv ?_
  norm_num [mul_pow] <;> ring

theorem exercise414 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan (t^2))^2/4) (x*arctan (x^2)/(1+x^4)) x := by
  refine (((((hasDerivAt_id' x).pow 2).arctan).pow 2).div_const 4).congr_deriv ?_
  norm_num [← pow_mul] <;> ring

theorem exercise415 (x : ℝ) (h : 4 < x^2) :
    HasDerivAt (fun t : ℝ => (arccos (2/t))^2/4) (arccos (2/x)/(|x| * √(x^2-4))) x := by
  refine (((secantD 2 x (by norm_num) (by nlinarith)).pow 2).div_const 4).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

set_option maxHeartbeats 800000 in
theorem exercise416 (x : ℝ) (h : 1 < x^4) :
    HasDerivAt (fun t : ℝ => (arccos (1/t^2))^2/4) (x*arccos (1/x^2)/(x^2*√(x^4-1))) x := by
  have hsq : (1:ℝ)^2 < (x^2)^2 := by rw [one_pow,← pow_mul]; exact h
  have hd := secantD 1 (x^2) one_pos hsq
  rw [abs_of_nonneg (sq_nonneg x), one_pow, ← pow_mul] at hd
  have hs : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have chain := hd.comp x hs
  have hc : HasDerivAt (fun t : ℝ => arccos (1/t^2)) (1/(x^2*√(x^4-1))*(2*x)) x := chain
  apply ((hc.pow 2).div_const 4).congr_deriv
  norm_num <;> ring

theorem exercise417 (x : ℝ) (hx : 2 ≤ x) :
    (∫ t in (2:ℝ)..x, 1/(t*√(t^2-4)))=arccos (2/x)/2 := by
  refine (integratePositive (fun t => arccos (2/t)/2) hx ?_ ?_ (fun t ht => ?_)).trans ?_
  · intro t ht
    have p : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t ht
    have p : 0 < t := by linarith [ht.1]
    refine ((secantD 2 t (by norm_num) (by nlinarith [ht.1])).div_const 2).congr_deriv ?_
    rw [abs_of_pos p]; norm_num <;> ring
  · have p : 0 < t := by linarith [ht.1]
    positivity
  · norm_num

theorem exercise418 (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, 1/((2*t+2)*√t))=arctan (√x) := by
  refine (integratePositive (fun t => arctan (√t)) hx (by fun_prop) ?_ ?_).trans ?_
  · intro t ht
    have p := ht.1
    refine ((hasDerivAt_id' t).sqrt p.ne').arctan.congr_deriv ?_
    rw [sq_sqrt p.le]; field_simp <;> ring
  · intro t ht
    have p := ht.1
    positivity
  · simp

theorem exercise419 (x : ℝ) :
    (∫ t in (-6:ℝ)..x, (sin t+t*cos t)/(1+t^2*(sin t)^2)) =
      arctan (x*sin x)-arctan (6*sin 6) := by
  have d (t : ℝ) : HasDerivAt (fun u => arctan (u*sin u))
      ((sin t+t*cos t)/(1+t^2*(sin t)^2)) t := by
    refine ((hasDerivAt_id' t).mul (hasDerivAt_sin t)).arctan.congr_deriv ?_
    simp only [Pi.mul_apply,mul_pow]; ring
  rw [integrateGlobal (f:=fun t => (sin t+t*cos t)/(1+t^2*(sin t)^2))
    _ (-6) x d (by fun_prop (disch := intro x; positivity)),sin_neg,neg_mul_neg]

theorem exercise420 (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, 2*exp (-2*t)/√(1-exp (-4*t)))=π/2-arcsin (exp (-2*x)) := by
  refine (integratePositive (fun t => -arcsin (exp (-2*t))) hx (by fun_prop) ?_
    (fun t _ => by positivity)).trans ?_
  · intro t ht
    have e : (exp (-2*t))^2=exp (-4*t) := by rw [← doubleExp]; congr 1; ring
    have p : (exp (-2*t))^2<1 := by rw [e,exp_lt_one_iff]; linarith [ht.1]
    refine (asinD (((hasDerivAt_id' t).const_mul (-2)).exp) p).neg.congr_deriv ?_
    rw [e]; ring
  · rw [mul_zero,exp_zero,arcsin_one]; ring

theorem exercise426 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => arctan (log t)) (1/(x*(1+(log x)^2))) x := by
  exact (hasDerivAt_log hx.ne').arctan.congr_deriv (by field_simp <;> ring)

/-- At zero the lower endpoint is interpreted by a right-hand limit. -/
theorem exercise421 (x : ℝ) (hx : 0 < x) :
    Tendsto (fun a : ℝ => ∫ t in a..x, 1/(t+t*(log t)^2))
      (𝓝[>] 0) (𝓝 (arctan (log x)+π/2)) := by
  have t := (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_log_nhdsGT_zero
  have h := t.const_sub (arctan (log x))
  rw [sub_neg_eq_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).eventually
      (gt_mem_nhds hx)] with a (ha : 0 < a) (ax : a < x)
  symm
  apply integrate (fun t => arctan (log t)) ax.le
  · intro u hu
    rw [show u+u*(log u)^2=u*(1+(log u)^2) by ring]
    exact exercise426 u (ha.trans_le hu.1)
  · intro u hu
    have p := ha.trans_le hu.1
    fun_prop (disch := positivity)

theorem exercise422 (x : ℝ) (h : x^2 < 1) :
    HasDerivAt (fun t => (arcsin t)^2/2-π^2/8) (arcsin x/√(1-x^2)) x ∧
    (arcsin (-1))^2/2-π^2/8=0 :=
  ⟨(exercise411 x h).sub_const _,by rw [arcsin_neg_one]; ring⟩

theorem exercise423 (x : ℝ) (hx : x < 0) :
    HasDerivAt (fun t => arcsin (exp t)) (exp x/√(1-exp (2*x))) x := by
  rw [doubleExp]
  exact asinD (hasDerivAt_exp x) (by rw [← doubleExp,exp_lt_one_iff]; linarith)

theorem exercise425 (x : ℝ) (hx : 0 < x) (h : (log x)^2 < 1) :
    HasDerivAt (fun t => arcsin (log t)) (1/(x*√(1-(log x)^2))) x :=
  (asinD (hasDerivAt_log hx.ne') h).congr_deriv (by ring)

theorem exercise427 (x : ℝ) (h : 4*x^2 < 1) :
    HasDerivAt (fun t => -((arccos (2*t))^2)/4) (arccos (2*x)/√(1-4*x^2)) x := by
  have d := acosD ((hasDerivAt_id' x).const_mul 2) (by nlinarith)
  refine ((d.pow 2).neg.div_const 4).congr_deriv ?_
  norm_num [mul_pow] <;> ring

theorem exercise428 (x : ℝ) (hx : x < 0) :
    HasDerivAt (fun t => -((arccos (exp t))^2)/2)
      (exp x*arccos (exp x)/√(1-exp (2*x))) x := by
  have d := acosD (hasDerivAt_exp x) (by rw [← doubleExp,exp_lt_one_iff]; linarith)
  refine ((d.pow 2).neg.div_const 2).congr_deriv ?_
  rw [doubleExp]; norm_num <;> ring

theorem exercise429 :
    (∫ x in (0:ℝ)..1/2, tan (arcsin x)/√(1-x^2))= -log (√(1-(1/2)^2)) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : x^2 < 1 := by
    nlinarith [hx.1,hx.2]
  have q (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : 0 < cos (arcsin x) := by
    rw [cos_arcsin]; exact sqrt_pos.2 (sub_pos.mpr (p x hx))
  refine (integrate (fun x => -log (cos (arcsin x))) (by norm_num : (0:ℝ) ≤ 1/2)
    ?_ ?_).trans ?_
  · intro x hx
    exact ((exercise332 _ (q x hx).ne').comp x (unitAsin x (p x hx))).congr_deriv (by ring)
  · intro x hx
    exact ((hasDerivAt_tan (q x hx).ne').continuousAt.comp
      (unitAsin x (p x hx)).continuousAt).div (by fun_prop) (q x hx |>
        fun h => by rw [cos_arcsin] at h; exact h.ne')
  · rw [cos_arcsin,arcsin_zero,cos_zero,log_one]; ring

theorem exercise430 :
    (∫ x in (1/4:ℝ)..1/2, tan (arccos x)/√(1-x^2))=log (1/2)-log (1/4) := by
  have p (x : ℝ) (hx : x ∈ Set.Icc (1/4:ℝ) (1/2)) : x^2 < 1 := by
    nlinarith [hx.1,hx.2]
  have q (x : ℝ) (hx : x ∈ Set.Icc (1/4:ℝ) (1/2)) : cos (arccos x)=x :=
    cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  refine (integrate (fun x => log (cos (arccos x))) (by norm_num : (1/4:ℝ) ≤ 1/2)
    ?_ ?_).trans ?_
  · intro x hx
    have d := acosD (hasDerivAt_id' x) (p x hx)
    refine (d.cos.log (by rw [q x hx]; linarith [hx.1])).congr_deriv ?_
    rw [tan_eq_sin_div_cos]; ring
  · intro x hx
    have nz : cos (arccos x) ≠ 0 := by rw [q x hx]; linarith [hx.1]
    exact ((hasDerivAt_tan nz).continuousAt.comp continuous_arccos.continuousAt).div
      (by fun_prop) (sqrt_pos.2 (sub_pos.mpr (p x hx))).ne'
  · rw [q _ (by constructor <;> norm_num),q _ (by constructor <;> norm_num)]

theorem exercise431 :
    (∫ x in (0:ℝ)..1/2, sin (arctan x)/(1+x^2))=1-cos (arctan (1/2)) := by
  refine (integrateGlobal (f:=fun x => sin (arctan x)/(1+x^2))
    (fun x => -cos (arctan x)) 0 (1/2)
    (fun x => (hasDerivAt_arctan x).cos.neg.congr_deriv (by ring))
    (by fun_prop (disch := intro x; positivity))).trans ?_
  rw [arctan_zero,cos_zero]; ring

theorem exercise432 :
    (∫ x in (0:ℝ)..1/2, cos (arctan x)/(1+x^2))=sin (arctan (1/2)) := by
  refine (integrateGlobal (f:=fun x => cos (arctan x)/(1+x^2))
    (fun x => sin (arctan x)) 0 (1/2)
    (fun x => (hasDerivAt_arctan x).sin.congr_deriv (by ring))
    (by fun_prop (disch := intro x; positivity))).trans ?_
  rw [arctan_zero,sin_zero,sub_zero]

theorem exercise433 (A : ℝ) :
    (∫ t in (-A)..A, 1/(1+t^2))=2*arctan A ∧
    Tendsto (fun b : ℝ => ∫ t in (-b)..b, 1/(1+t^2)) atTop (𝓝 π) := by
  have h (x : ℝ) : (∫ t in (-x)..x, 1/(1+t^2))=2*arctan x := by
    rw [integral_one_div_one_add_sq,arctan_neg]; ring
  refine ⟨h A,?_⟩
  simp only [h]
  have d : Tendsto arctan atTop (𝓝 (π/2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have e := d.const_mul 2
  rw [show 2*(π/2)=π by ring] at e
  exact e

theorem exercise434 (B : ℝ) (h : 1 ≤ B) :
    (∫ t in (1:ℝ)..B, 1/(t*√(t^2-1)))=arccos (1/B) := by
  refine (integratePositive (fun t => arccos (1/t)) h ?_ ?_ ?_).trans ?_
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    have d := secantD 1 x one_pos (by nlinarith [hx.1])
    rw [abs_of_pos (by linarith [hx.1] : 0 < x),one_pow] at d
    exact d
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    positivity
  · norm_num

theorem exercise434Limit :
    Tendsto (fun b : ℝ => ∫ t in (1:ℝ)..b, 1/(t*√(t^2-1))) atTop (𝓝 (π/2)) := by
  have t := (continuous_arccos.tendsto 0).comp
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  rw [arccos_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [exercise434 x hx,one_div]; rfl

theorem exercise435 (x : ℝ) (h : sin x ≠ 0) :
    HasDerivAt (fun t => -arctan (√2*(cos t/sin t))/√2) (1/(1+(cos x)^2)) x := by
  have d := (hasDerivAt_cos x).div (hasDerivAt_sin x) h
  refine (((d.const_mul (√2)).arctan.neg).div_const (√2)).congr_deriv ?_
  have e : (√2)^2=2 := sq_sqrt (by norm_num)
  rw [mul_pow,e,Pi.div_apply]
  field_simp
  <;> nlinarith [sin_sq_add_cos_sq x,congrArg (fun z : ℝ => z*(cos x)^2) (sin_sq_add_cos_sq x)]

/-- Clearing the positive denominator and squaring gives an algebraic
intersection test on the branch 2x²-1 > 0. -/
def crossing (x : ℝ) := (2*x^2-1)^2*(1+4*x^2)^3

theorem exercise436 :
    ∃ t ∈ Set.Icc (0.763092:ℝ) 0.763093,
      2*t^2-1 = 1/(√(1+4*t^2))^3 ∧
      2*(-t)^2-1 = 1/(√(1+4*(-t)^2))^3 := by
  have c : Continuous crossing := by unfold crossing; fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0.763092:ℝ) ≤ 0.763093 by norm_num)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc (crossing 0.763092) (crossing 0.763093)
      by constructor <;> norm_num [crossing])
  have p : 0 < 2*t^2-1 := by nlinarith [ht.1]
  have e : ((2*t^2-1)*(√(1+4*t^2))^3)^2=1 := by
    rw [mul_pow,show ((√(1+4*t^2))^3)^2=((√(1+4*t^2))^2)^3 by ring,sq_sqrt (by positivity)]
    exact eq
  have q : 0 < (2*t^2-1)*(√(1+4*t^2))^3 := mul_pos p (by positivity)
  have r : 2*t^2-1 = 1/(√(1+4*t^2))^3 := by
    rw [eq_div_iff (by positivity : (√(1+4*t^2))^3 ≠ 0)]
    nlinarith
  exact ⟨t,ht,r,by rw [neg_sq]; exact r⟩

theorem exercise436Area (t : ℝ) :
    (∫ x in (-t)..t, 1/(√(1+4*x^2))^3-(2*x^2-1)) =
      2*(t/√(1+4*t^2)-2*t^3/3+t) := by
  let F := fun x : ℝ => x/√(1+4*x^2)-(2*x^3/3-x)
  have d (x : ℝ) : HasDerivAt F (1/(√(1+4*x^2))^3-(2*x^2-1)) x := by
    have p : 0 < 1+4*x^2 := by positivity
    have q := sqrt_pos.2 p
    have i := hasDerivAt_id' x
    have a : HasDerivAt (fun u : ℝ => u/√(1+4*u^2)) (1/(√(1+4*x^2))^3) x := by
      refine (i.div ((((i.pow 2).const_mul 4).const_add 1).sqrt p.ne') q.ne').congr_deriv ?_
      norm_num <;> field_simp <;> nlinarith [sq_sqrt p.le]
    have b : HasDerivAt (fun u : ℝ => 2*u^3/3-u) (2*x^2-1) x := by
      refine ((((i.pow 3).const_mul 2).div_const 3).sub i).congr_deriv ?_
      norm_num <;> ring
    exact a.sub b
  rw [integrateGlobal (f:=fun x => 1/(√(1+4*x^2))^3-(2*x^2-1)) F (-t) t d
    (by fun_prop (disch := intro x; positivity))]
  unfold F
  rw [neg_sq]; ring

/-- Exercise 437 prints the same parabola twice. Every point coincides. -/
theorem exercise437 (a b : ℝ) :
    (∀ x : ℝ, x^2-1=x^2-1) ∧ (∫ x in a..b, |(x^2-1)-(x^2-1)|)=0 := by
  simp

theorem exercise438 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..x, √(1-t^2)) = x*√(1-x^2)/2+arcsin x/2 := by
  refine (integratePositive (fun t => t*√(1-t^2)/2+arcsin t/2) hx.1 (by fun_prop)
    ?_ (fun _ _ => sqrt_nonneg _)).trans ?_
  · intro t ht
    have p : t^2 < 1 := by nlinarith [ht.1,ht.2.trans_le hx.2]
    have q := sqrt_pos.2 (sub_pos.mpr p)
    have i := hasDerivAt_id' t
    have d := (((i.pow 2).const_sub 1).sqrt (sub_pos.mpr p).ne')
    refine (((i.mul d).div_const 2).add ((unitAsin t p).div_const 2)).congr_deriv ?_
    norm_num <;> field_simp <;> nlinarith [sq_sqrt (sub_nonneg.mpr p.le)]
  · simp

/-- Three-decimal enclosure of the bounded area using only rational
arithmetic after the intersection equation is substituted. -/
theorem exercise436Bounds (t : ℝ) (ht : t ∈ Set.Icc (0.763092:ℝ) 0.763093)
    (eq : 2*t^2-1=1/(√(1+4*t^2))^3) :
    (∫ x in (-t)..t, 1/(√(1+4*x^2))^3-(2*x^2-1)) ∈
      Set.Ioo (1.7695:ℝ) 1.7705 := by
  have p : 0 < t := by linarith [ht.1]
  have e : t/√(1+4*t^2) = t*(1+4*t^2)*(2*t^2-1) := by
    rw [eq]
    field_simp
    <;> nlinarith [sq_sqrt (show (0:ℝ) ≤ 1+t^2*4 by positivity),
      sq_sqrt (show (0:ℝ) ≤ 1+4*t^2 by positivity)]
  have poly (x : ℝ) :
      2*(x*(1+4*x^2)*(2*x^2-1)-2*x^3/3+x)=16*x^5-16*x^3/3 := by ring
  rw [exercise436Area,e,poly]
  have lo (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.763092) ht.1 n
  have hi (n : ℕ) := pow_le_pow_left₀ p.le ht.2 n
  constructor <;> linarith only [lo 3,lo 5,hi 3,hi 5]

/-- The continuous extension at the origin has value one. -/
def sineIntegral (x : ℝ) := ∫ t in (0:ℝ)..x, sinc t

theorem exercise388Difference (k : ℕ) (hk : 1 ≤ k) :
    |sineIntegral (2*π*k)-sineIntegral (2*π*(k+1:ℝ))| ≤
      1/((k:ℝ)*(2*k+1)*π) := by
  let a := 2*π*k
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < a := by
    have q : (0:ℝ)<k := by linarith
    unfold a
    positivity
  have i (u v : ℝ) : IntervalIntegrable sinc volume u v := continuous_sinc.intervalIntegrable _ _
  have s (t : ℝ) : sin (t+a)=sin t := by
    rw [show t+a=t+k*(2*π) by unfold a; ring,sin_add_nat_mul_two_pi]
  have l : (∫ t in (0:ℝ)..π, sinc (t+a)+sinc (t+(a+π))) =
      ∫ t in (0:ℝ)..π, sin t/(t+a)-sin t/(t+a+π) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le pi_pos.le]
    intro t ht
    have q := ht.1
    change sinc (t+a)+sinc (t+(a+π)) = sin t/(t+a)-sin t/(t+a+π)
    rw [sinc_of_ne_zero (show t+a ≠ 0 by positivity),← add_assoc,
      sinc_of_ne_zero (show t+a+π ≠ 0 by positivity),sin_add_pi,s,neg_div,sub_eq_add_neg]
  have c (z : ℝ) : IntervalIntegrable (fun t => sinc (t+z)) volume 0 π :=
    (continuous_sinc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (c a) (c (a+π)),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    zero_add,zero_add,add_comm π a,
    intervalIntegral.integral_add_adjacent_intervals (i a (a+π)) (i (a+π) _)] at l
  have e : 2*π*(k+1:ℝ)=π+(a+π) := by unfold a; ring
  unfold sineIntegral
  rw [e,abs_sub_comm,← intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a _),
    add_sub_cancel_left,l]
  exact exercise388 k kp

/-- The least nonnegative cutoff exists and is characterized by equality
in the area test. The defining equation retains both exponential terms. -/
theorem exercise377Least :
    ∃ t : ℝ, 0 ≤ t ∧ (∫ x in t..t+10, x*exp (-(x^2)))=0.01 ∧
      ∀ N : ℝ, 0 ≤ N → (∫ x in N..N+10, x*exp (-(x^2))) ≤ 0.01 → t ≤ N := by
  let f := fun t : ℝ => (exp (-(t^2))-exp (-((t+10)^2)))/2
  have c : Continuous f := by unfold f; fun_prop
  have hi : f 10 ≤ 0.01 := by
    have q := exercise377Bound 10 (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<50)])
    rw [gaussianArea] at q
    exact q
  have lo : 0.01 ≤ f 0 := by
    have e : exp (-100) ≤ 1/101 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 100])
    unfold f
    norm_num
    linarith
  let S := Set.Icc (0:ℝ) 10 ∩ {t | f t ≤ 0.01}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_le c continuous_const)
  have ne : S.Nonempty := ⟨10,⟨by norm_num,le_rfl⟩,hi⟩
  obtain ⟨t,ht,m⟩ := compact.exists_isMinOn ne continuous_id.continuousOn
  have u : f t ≤ 0.01 := ht.2
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' ht.1.1 c.continuousOn
    (show (0.01:ℝ) ∈ Set.Icc (f t) (f 0) from ⟨u,lo⟩)
  have tr : t ≤ r := m (show r ∈ S from ⟨⟨hr.1,hr.2.trans ht.1.2⟩,eq.le⟩)
  have e := le_antisymm tr hr.2
  refine ⟨t,ht.1.1,?_,?_⟩
  · rw [gaussianArea,e]; exact eq
  · intro N hN h
    rw [gaussianArea] at h
    rcases le_total N 10 with h10|h10
    · exact m (show N ∈ S from ⟨⟨hN,h10⟩,h⟩)
    · exact ht.1.2.trans h10

end PhysicsDegree.Integration.Special
end
