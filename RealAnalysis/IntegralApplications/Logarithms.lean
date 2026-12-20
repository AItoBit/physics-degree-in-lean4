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
namespace PhysicsDegree.IntegralApplications.Logarithms

open Real Set

theorem law15 (x : ℝ) (h : 0 < x) : HasDerivAt log (1/x) x := by
  simpa only [one_div] using Real.hasDerivAt_log h.ne'

theorem law16 : ContinuousOn log (Ioi 0) :=
  fun x hx => (law15 x hx).continuousAt.continuousWithinAt

theorem law17 (x : ℝ) (h : x ≠ 0) : HasDerivAt (fun t => log |t|) (1/x) x := by
  simp only [Real.log_abs,one_div]
  exact Real.hasDerivAt_log h

theorem law18 (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    log 1 = 0 ∧ log (a*b) = log a + log b ∧ log (a/b) = log a - log b ∧
    log (a^r) = r*log a :=
  ⟨Real.log_one, Real.log_mul ha.ne' hb.ne', Real.log_div ha.ne' hb.ne', Real.log_rpow ha _⟩

theorem law19 (p q r : ℝ) :
    exp p * exp q = exp (p+q) ∧ exp p / exp q = exp (p-q) ∧
    (exp p)^r = exp (p*r) := by
  rw [Real.exp_add,Real.exp_sub,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  exact ⟨rfl,rfl,rfl⟩

theorem law20 (a x : ℝ) (h : 0 < a) :
    HasDerivAt (fun t : ℝ => a^t) (a^x*log a) x := by
  simp_rw [Real.rpow_def_of_pos h]
  apply ((hasDerivAt_id' x).const_mul (log a)).exp.congr_deriv
  ring

theorem law20Primitive (a x : ℝ) (h : 0 < a) (k : log a ≠ 0) :
    HasDerivAt (fun t : ℝ => a^t/log a) (a^x) x := by
  apply ((law20 a x h).div_const _).congr_deriv
  field_simp

theorem law21 (a x : ℝ) (h : 0 < x) :
    HasDerivAt (fun t => logb a t) (1/(x*log a)) x := by
  unfold Real.logb
  apply ((law15 x h).div_const _).congr_deriv
  rw [div_div]

theorem example35A (x : ℝ) (h1 : ((5 * (x ^ 3)) - 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((5 * (t ^ 3)) - 2)))
      (15*x^2/(5*x^3-2)) x := by
  convert ((((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).sub (hasDerivAt_const x (2 : ℝ))).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example35B (x : ℝ) (h1 : (3 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (3 * t)) ^ 2))
      (2*log (3*x)/x) x := by
  have h : x ≠ 0 := by intro e; simp [e] at h1
  convert ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).log h1).pow 2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint35A (x : ℝ) (h1 : ((2 * (x ^ 2)) + x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((2 * (t ^ 2)) + t)))
      ((4*x+1)/(2*x^2+x)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_id' x)).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint35B (x : ℝ) (h1 : (x ^ 3) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (t ^ 3)) ^ 2))
      (6*log (x^3)/x) x := by
  have h : x ≠ 0 := by intro e; simp [e] at h1
  convert ((((hasDerivAt_id' x).pow 3).log h1).pow 2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example36 (x : ℝ) (h1 : ((x ^ 2) + 4) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log ((t ^ 2) + 4)) / 2))
      (x/(x^2+4)) x := by
  convert (((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (4 : ℝ))).log h1).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint36 (x : ℝ) (h1 : ((x ^ 3) + 6) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log ((t ^ 3) + 6)) / 3))
      (x^2/(x^3+6)) x := by
  convert (((((hasDerivAt_id' x).pow 3).add (hasDerivAt_const x (6 : ℝ))).log h1).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example38A (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((exp (3 * t)) * (exp (t ^ 2))))
      (exp (3*x)*exp (x^2)*(3+2*x)) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).exp).mul (((hasDerivAt_id' x).pow 2).exp)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example38B (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (3 * (t ^ 2))))
      (6*x*exp (3*x^2)) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).exp) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint38A (x : ℝ) (h1 : (exp (5 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((exp (t ^ 2)) / (exp (5 * t))))
      (exp (x^2)/exp (5*x)*(2*x-5)) x := by
  convert ((((hasDerivAt_id' x).pow 2).exp).div (((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x)).exp) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint38B (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((exp (2 * t)) ^ 3))
      (6*exp (2*x)^3) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).exp).pow 3) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example39 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(exp (-(t ^ 2)))))
      (2*x*exp (-(x^2))) x := by
  convert (((((hasDerivAt_id' x).pow 2).neg).exp).neg) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint39 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((4 * (exp (3 * t))) / 3))
      (4*exp (3*x)) x := by
  convert (((hasDerivAt_const x (4 : ℝ)).mul (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).exp)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example40B (x : ℝ) (h1 : ((7 * (x ^ 2)) + 4) ≠ 0)  (h3 : (log 8) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log ((7 * (t ^ 2)) + 4)) / (log 8)))
      (14*x/((7*x^2+4)*log 8)) x := by
  convert (((((hasDerivAt_const x (7 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (4 : ℝ))).log h1).div ((hasDerivAt_const x (8 : ℝ)).log (by norm_num)) h3) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint40B (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) (h2 : (sqrt ((x ^ 2) + 1)) ≠ 0)  (h4 : (log 3) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (sqrt ((t ^ 2) + 1))) / (log 3)))
      (x/((x^2+1)*log 3)) x := by
  have hr := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  convert ((((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt h1).log h2).div ((hasDerivAt_const x (3 : ℝ)).log (by norm_num)) h4) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring_nf <;> rw [Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)] <;> ring)

theorem example37 : log 9 - 2*log 3 + log (1/3) = log (1/3) := by
  have h := Real.log_pow 3 2
  norm_num at h
  linarith

theorem checkpoint37 : log 8-log 2-log (1/4) = log 16 := by
  rw [← Real.log_div (by norm_num) (by norm_num),← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem example40A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (4:ℝ)^t*2^(t^2)) (4^x*2^(x^2)*(log 4+2*x*log 2)) x := by
  have h := (law20 2 (x^2) (by norm_num)).comp x (hasDerivAt_pow 2 x)
  apply ((law20 4 x (by norm_num)).mul h).congr_deriv
  norm_num <;> ring

theorem checkpoint40A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (4:ℝ)^(t^4)) (4^(x^4)*log 4*(4*x^3)) x := by
  have h := (law20 4 (x^4) (by norm_num)).comp x (hasDerivAt_pow 4 x)
  apply h.congr_deriv
  norm_num

theorem example41 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -1/((2:ℝ)^(3*t)*log 2)) (3/2^(3*x)) x := by
  have h := (law20 2 (3*x) (by norm_num)).comp x ((hasDerivAt_id' x).const_mul 3)
  have k := Real.log_pos (by norm_num : (1:ℝ)<2)
  have p := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (3*x)
  apply ((hasDerivAt_const x (-1:ℝ)).div (h.mul_const (log 2)) (mul_pos p k).ne').congr_deriv
  simp only [Function.comp_apply]
  field_simp
  <;> ring

theorem checkpoint41 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2:ℝ)^(t^3)/(3*log 2)) (x^2*2^(x^3)) x := by
  have h := (law20 2 (x^3) (by norm_num)).comp x (hasDerivAt_pow 3 x)
  have k := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply (h.div_const (3*log 2)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise295 (x : ℝ) (h1 : (2 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (2 * t)))
      (1/x) x := by
  have h : x ≠ 0 := by intro e; simp [e] at h1
  convert (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise296 (x : ℝ) (h1 : ((2 * x) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((2 * t) + 1)))
      (2/(2*x+1)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise297 (x : ℝ) (h1 : x ≠ 0) (h2 : (log x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (log t)))
      (-1/(x*log x^2)) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).log h1) h2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise298 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log t) / 3))
      (1/(3*x)) x := by
  convert (((hasDerivAt_id' x).log h1).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise299 (x : ℝ) (h1 : (1 + x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (1 + t)))
      (1/(1+x)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise300 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log t) / t))
      ((1-log x)/x^2) x := by
  convert (((hasDerivAt_id' x).log h1).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise301 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (t * (log t)))
      (log x+1) x := by
  convert ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log h1)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise302 (x : ℝ) (h1 : x ≠ 0)  (h3 : (log 10) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log t) / (log 10)))
      (1/(x*log 10)) x := by
  convert (((hasDerivAt_id' x).log h1).div ((hasDerivAt_const x (10 : ℝ)).log (by norm_num)) h3) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise303 (x : ℝ) (h1 : (sin x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (sin t)))
      (cos x/sin x) x := by
  convert (((hasDerivAt_id' x).sin).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise304 (x : ℝ) (h1 : x ≠ 0) (h2 : (log x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (log t)))
      (1/(x*log x)) x := by
  convert (((hasDerivAt_id' x).log h1).log h2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise305 (x : ℝ) (h1 : (4 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (7 * (log (4 * t))))
      (7/x) x := by
  have h : x ≠ 0 := by intro e; simp [e] at h1
  convert ((hasDerivAt_const x (7 : ℝ)).mul (((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x)).log h1)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise306 (x : ℝ) (h1 : ((4 * x) ^ 7) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((4 * t) ^ 7)))
      (7/x) x := by
  have h : x ≠ 0 := by intro e; simp [e] at h1
  convert ((((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x)).pow 7).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise307 (x : ℝ) (h1 : cos x ≠ 0) (h2 : (tan x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (tan t)))
      (1/(cos x^2*tan x)) x := by
  apply ((Real.hasDerivAt_tan h1).log h2).congr_deriv
  rw [div_div]

theorem exercise308 (x : ℝ) (h1 : cos (3 * x) ≠ 0) (h2 : (tan (3 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (tan (3 * t))))
      (3/(cos (3*x)^2*tan (3*x))) x := by
  convert (((Real.hasDerivAt_tan (x := (3 * x)) h1).comp x ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))).log h2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise309 (x : ℝ) (h1 : ((cos x) ^ 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((cos t) ^ 2)))
      (-2*sin x/cos x) x := by
  have h : cos x ≠ 0 := by intro e; simp [e] at h1
  convert ((((hasDerivAt_id' x).cos).pow 2).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise316 (x : ℝ) (h1 : (sin x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (sin t)))
      (cos x/sin x) x := by
  convert (((hasDerivAt_id' x).sin).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise318 (x : ℝ) (h1 : (sin (3 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (sin (3 * t))) / 3))
      (cos (3*x)/sin (3*x)) x := by
  convert (((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sin).log h1).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise319 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((log t) ^ 3) / 3))
      (log x^2/x) x := by
  convert ((((hasDerivAt_id' x).log h1).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise320 (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt ((t ^ 2) + 1)))
      (x/√(x^2+1)) x := by
  convert ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise321 (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) (h2 : ((x ^ 2) - 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((sqrt ((t ^ 2) + 1)) * (sqrt ((t ^ 2) - 1))))
      (x/√(x^2+1)*√(x^2-1)+√(x^2+1)*(x/√(x^2-1))) x := by
  convert (((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt h1).mul ((((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (1 : ℝ))).sqrt h2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise322 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (sin t)))
      (exp (sin x)*cos x) x := by
  convert (((hasDerivAt_id' x).sin).exp) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise324 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp ((exp 1) * t)))
      (exp (exp 1*x)*exp 1) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).exp).mul (hasDerivAt_id' x)).exp) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise329 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (exp (-(log t))))
      (-exp (-log x)/x) x := by
  convert ((((hasDerivAt_id' x).log h1).neg).exp) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise347 (x : ℝ) (h1 : x ≠ 0) (h2 : (log x) ≠ 0) (h3 : (log (log x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (log (log t))))
      (1/(x*log x*log (log x))) x := by
  convert ((((hasDerivAt_id' x).log h1).log h2).log h3) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise310Primitive (x : ℝ) (h1 : (3 + x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (3 + t)))
      (1/(3+x)) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).add (hasDerivAt_id' x)).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise310 : (∫ x : ℝ in 0..1, 1/(3+x)) = log 4-log 3 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (log (3 + t))) (1/(3+x)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise310Primitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => 1/(3+x)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise311Primitive (x : ℝ) (h1 : (3 + (2 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (3 + (2 * t))) / 2))
      (1/(3+2*x)) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).add ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).log h1).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise311 : (∫ x : ℝ in 0..1, 1/(3+2*x)) = (log 5-log 3)/2 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => ((log (3 + (2 * t))) / 2)) (1/(3+2*x)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise311Primitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => 1/(3+2*x)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise312Primitive (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log ((t ^ 2) + 1)) / 2))
      (x/(x^2+1)) x := by
  convert (((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).log h1).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise312 : (∫ x : ℝ in 0..2, x/(x^2+1)) = log 5/2 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((log ((t ^ 2) + 1)) / 2)) (x/(x^2+1)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise312Primitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => x/(x^2+1)) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise313Primitive (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) - (log ((t ^ 2) + 1))) / 2))
      (x^3/(x^2+1)) x := by
  convert ((((hasDerivAt_id' x).pow 2).sub ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).log h1)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise313 : (∫ x : ℝ in 0..2, x^3/(x^2+1)) = (4-log 5)/2 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => (((t ^ 2) - (log ((t ^ 2) + 1))) / 2)) (x^3/(x^2+1)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise313Primitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => x^3/(x^2+1)) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise314 : (∫ x : ℝ in 2..exp 1, 1/(x*log x)) = -log (log 2) := by
  simp_rw [show ∀ x y : ℝ, 1/(x*y) = x⁻¹/y by intros; rw [← div_div,one_div]]
  rw [integral_inv_div_log (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])]
  simp

theorem exercise315 : (∫ x : ℝ in 2..exp 1, 1/(x*log x^2)) = (log 2)⁻¹-1 := by
  simp_rw [show ∀ x y : ℝ, 1/(x*y) = x⁻¹/y by intros; rw [← div_div,one_div]]
  rw [integral_inv_div_log_sq (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])]
  simp

theorem exercise317 : (∫ x : ℝ in 0..π/4, tan x) = -log (√2/2) := by
  have hp (x : ℝ) (hx : x ∈ uIcc 0 (π/4)) : cos x ≠ 0 := by
    rw [uIcc_of_le (by positivity : 0 ≤ π/4)] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩).ne'
  have d : ∀ x ∈ uIcc 0 (π/4), HasDerivAt (fun t => -log (cos t)) (tan x) x := by
    intro x hx
    apply ((Real.hasDerivAt_cos x).log (hp x hx)).neg.congr_deriv
    rw [Real.tan_eq_sin_div_cos]
    ring
  have c : ContinuousOn tan (uIcc 0 (π/4)) :=
    fun x hx => (Real.continuousAt_tan.mpr (hp x hx)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp [Real.cos_pi_div_four]

theorem logDifferentiation (f : ℝ → ℝ) (x v : ℝ) (hx : 0 < x)
    (h : HasDerivAt f v x) :
    HasDerivAt (fun t => t^(f t)) (x^(f x)*(f x/x+log x*v)) x := by
  have hd := (((Real.hasDerivAt_log hx.ne').mul h).exp)
  have he : HasDerivAt (fun t => exp (log t*f t)) (x^(f x)*(f x/x+log x*v)) x := by
    apply hd.congr_deriv
    simp only [Pi.mul_apply,Real.rpow_def_of_pos hx]
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact Real.rpow_def_of_pos ht _

theorem exercise323 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^(-1/t)) (x^(-1/x)*((log x-1)/x^2)) x := by
  have h := (hasDerivAt_const x (-1:ℝ)).div (hasDerivAt_id' x) hx.ne'
  apply (logDifferentiation (fun t => -1/t) x _ hx h).congr_deriv
  field_simp <;> ring

theorem exercise325 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^(exp 1)) (x^(exp 1)*(exp 1/x)) x := by
  simpa using logDifferentiation (fun _ => exp 1) x 0 hx (hasDerivAt_const x _)

theorem exercise326 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^(exp 1*t)) (x^(exp 1*x)*exp 1*(1+log x)) x := by
  apply (logDifferentiation (fun t => exp 1*t) x _ hx ((hasDerivAt_id' x).const_mul (exp 1))).congr_deriv
  field_simp <;> ring

theorem exercise327 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => √t*t^(1/3:ℝ)*t^(1/6:ℝ)) 1 x := by
  apply (hasDerivAt_id' x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
  rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,← Real.rpow_add ht,
    show (1:ℝ)/2+1/3+1/6 = 1 by norm_num,Real.rpow_one]

theorem exercise328 (x : ℝ) (hx : 0 < x) (h : log x ≠ 0) :
    HasDerivAt (fun t : ℝ => t^(-1/log t)) 0 x := by
  apply (logDifferentiation (fun t => -1/log t) x _ hx
    ((hasDerivAt_const x (-1:ℝ)).div (Real.hasDerivAt_log hx.ne') h)).congr_deriv
  field_simp <;> ring

theorem exercise330 (x : ℝ) (hx : x ≠ 0) :
    (∫ t : ℝ in 5..10, 1/t) - (∫ t in 5*x..10*x, 1/t) = 0 := by
  rw [integral_one_div_of_pos (by norm_num) (by norm_num)]
  rcases hx.lt_or_gt with h|h
  · rw [integral_one_div_of_neg (by linarith) (by linarith)]
    rw [show 10*x/(5*x) = 10/5 by field_simp,sub_self]
  · rw [integral_one_div_of_pos (by positivity) (by positivity)]
    rw [show 10*x/(5*x) = 10/5 by field_simp,sub_self]

theorem exercise331 :
    (∫ x : ℝ in 1..exp π, 1/x) + (∫ x : ℝ in (-2)..(-1), 1/x) = π-log 2 := by
  rw [integral_one_div_of_pos one_pos (by positivity),integral_one_div_of_neg (by norm_num) (by norm_num)]
  norm_num [Real.log_div,sub_eq_add_neg]

theorem exercise332 (x : ℝ) (h : 0 < x) :
    HasDerivAt (fun u => ∫ t : ℝ in u..1, 1/t) (-1/x) x := by
  have hd : HasDerivAt (fun u => -log u) (-1/x) x := by
    rw [neg_div]
    exact (law15 x h).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t (ht : 0 < t)
  rw [integral_one_div_of_pos ht one_pos,one_div,Real.log_inv]

theorem exercise333 (x : ℝ) (h : 0 < x) :
    HasDerivAt (fun u => ∫ t : ℝ in u..u^2, 1/t) (1/x) x := by
  apply (law15 x h).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t (ht : 0 < t)
  rw [integral_one_div_of_pos ht (by positivity),show t^2/t=t by field_simp]

theorem exercise334 (x : ℝ) (h : cos x ≠ 0) (k : 1/cos x + tan x ≠ 0) :
    HasDerivAt (fun t => log (1/cos t + tan t)) (1/cos x) x := by
  apply ((((hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_cos x) h).add
    (Real.hasDerivAt_tan h)).log k).congr_deriv
  simp only [Pi.add_apply, Pi.div_apply]
  rw [Real.tan_eq_sin_div_cos] at k ⊢
  rw [← add_div] at k ⊢
  have hn : 1+sin x ≠ 0 := by
    intro he
    rw [he, zero_div] at k
    exact k rfl
  field_simp
  <;> ring

theorem exercise335 : (∫ x : ℝ in 1..exp 5, 5-log x) = exp 5-6 := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (by apply ContinuousOn.intervalIntegrable; intro t ht
        rw [uIcc_of_le (by exact Real.one_le_exp_iff.mpr (by norm_num) : 1 ≤ exp 5)] at ht
        exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt),
    intervalIntegral.integral_const,smul_eq_mul,integral_log,Real.log_exp,Real.log_one]
  ring

theorem exercise337 : (∫ x : ℝ in 1..2, log x) = 2*log 2-1 := by
  rw [integral_log,Real.log_one]
  ring

theorem exercise338 :
    π*(∫ x : ℝ in 1..2, log x^2) = π*(2*log 2^2-4*log 2+2) := by
  have hd (x : ℝ) (hx : x ∈ uIcc (1:ℝ) 2) :
      HasDerivAt (fun t => t*(log t^2-2*log t+2)) (log x^2) x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    have hn : x ≠ 0 := by linarith [hx.1]
    have h := Real.hasDerivAt_log hn
    apply ((hasDerivAt_id' x).mul (((h.pow 2).sub (h.const_mul 2)).add_const 2)).congr_deriv
    norm_num <;> field_simp <;> ring
  have hc : ContinuousOn (fun x : ℝ => log x^2) (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    intro x hx
    exact ((Real.continuousAt_log (by linarith [hx.1] : x ≠ 0)).pow 2).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,Real.log_one]
  ring

theorem exercise340 : (∫ x : ℝ in (1/2)..2, 2-1/x) = 3-log 4 := by
  have c : ContinuousOn (fun t : ℝ => 1/t) (uIcc (1/2) 2) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 2)]
    exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) c.intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul,integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem exercise342 : (∫ x : ℝ in 1..4, 1/x) = log 4 := by
  rw [integral_one_div_of_pos one_pos (by norm_num),div_one]

theorem exercise343 (x : ℝ) : HasDerivAt (fun t => log (t+√(t^2+1))) (1/√(x^2+1)) x := by
  rw [show (fun t : ℝ => log (t+√(t^2+1))) = arsinh by funext t; rw [Real.arsinh,add_comm (1:ℝ)]]
  simpa only [add_comm (1:ℝ),one_div] using Real.hasDerivAt_arsinh x

theorem exercise344 (x a : ℝ) (h : x+a ≠ 0) (k : x-a ≠ 0) :
    HasDerivAt (fun t => log ((t-a)/(t+a))) (2*a/(x^2-a^2)) x := by
  apply (((((hasDerivAt_id' x).sub_const a).div ((hasDerivAt_id' x).add_const a) h).log
    (div_ne_zero k h))).congr_deriv
  simp only [Pi.div_apply]
  rw [sq_sub_sq]
  field_simp <;> ring

theorem exercise346 (x a : ℝ) (h : 0 < x^2-a^2) (k : x+√(x^2-a^2) ≠ 0) :
    HasDerivAt (fun t => log (t+√(t^2-a^2))) (1/√(x^2-a^2)) x := by
  have p := Real.sqrt_pos.mpr h
  apply (((hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).sub_const (a^2)).sqrt h.ne')).log k).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise345 (x : ℝ) (hx : 0 < x) (h : 0 < 1-x^2) :
    HasDerivAt (fun t => log ((1+√(1-t^2))/t)) (-1/(x*√(1-x^2))) x := by
  have p := Real.sqrt_pos.mpr h
  have d := (((hasDerivAt_pow 2 x).const_sub 1).sqrt h.ne').const_add 1
  have k : (1+√(1-x^2))/x ≠ 0 := by positivity
  apply ((d.div (hasDerivAt_id' x) hx.ne').log k).congr_deriv
  norm_num <;> field_simp <;> nlinarith [Real.sq_sqrt h.le]

def speed (f : ℝ → ℝ) (x : ℝ) := √(1+(deriv f x)^2)

theorem logSpeed (x : ℝ) (h : 0 < x) : speed log x = √(1+1/x^2) := by
  rw [speed,(law15 x h).deriv,div_pow,one_pow]

theorem exercise336 : (∫ x : ℝ in 1..2, speed log x) = ∫ x : ℝ in 1..2, √(1+1/x^2) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact fun x hx => logSpeed x (by linarith [hx.1])

theorem exercise339 :
    (∫ x : ℝ in 1..2, 2*π*log x*speed log x) = ∫ x : ℝ in 1..2, 2*π*log x*√(1+1/x^2) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  intro t ht
  dsimp only
  rw [logSpeed t (by linarith [ht.1])]

theorem exercise341 : (∫ x : ℝ in 1..4, speed (fun t => 1/t) x) =
    ∫ x : ℝ in 1..4, √(1+1/x^4) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 4)]
  intro x hx
  have hn : x ≠ 0 := by linarith [hx.1]
  have h : HasDerivAt (fun t : ℝ => 1/t) (-1/x^2) x := by
    apply ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hn).congr_deriv
    ring
  rw [speed,h.deriv,div_pow,← pow_mul]
  norm_num

end PhysicsDegree.IntegralApplications.Logarithms
end
