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
namespace PhysicsDegree.Derivatives.Exponential

open Real

theorem law14 (x : ℝ) : HasDerivAt exp (exp x) x := Real.hasDerivAt_exp x

theorem law14Chain {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) :
    HasDerivAt (fun x => exp (f x)) (exp (f a)*d) a := h.exp

theorem law15 {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (hp : 0 < f a) :
    HasDerivAt (fun x => log (f x)) (d/f a) a := h.log hp.ne'

theorem law16 {f : ℝ → ℝ} {a b d : ℝ} (h : HasDerivAt f d a) (hb : 0 < b) :
    HasDerivAt (fun x => b^(f x)) (log b*d*b^(f a)) a :=
  HasDerivAt.const_rpow hb h

theorem law16Log {f : ℝ → ℝ} {a b d : ℝ} (h : HasDerivAt f d a) (hp : 0 < f a) :
    HasDerivAt (fun x => log (f x)/log b) (d/f a/log b) a :=
  (h.log hp.ne').div_const _

theorem example74 (x : ℝ) (h1 : cos (2 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (exp (tan (2 * t))))
      (exp (tan (2*x))*(1/cos (2*x)^2*2)) x := by
  convert (((Real.hasDerivAt_tan (x := (2 * x)) h1).comp x ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example75 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((exp (t ^ 2)) / t))
      ((exp (x^2)*2*x*x-exp (x^2))/x^2) x := by
  convert ((((hasDerivAt_id' x).pow 2).exp).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint50 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t * (exp (2 * t))))
      ((1+2*x)*exp (2*x)) x := by
  convert ((hasDerivAt_id' x).mul (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example76 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1000 * (exp (0.3 * t))))
      (300*exp (0.3*x)) x := by
  convert ((hasDerivAt_const x (1000 : ℝ)).mul (((hasDerivAt_const x (0.3 : ℝ)).mul (hasDerivAt_id' x)).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint51 :
    HasDerivAt (fun t : ℝ => (1000 * (exp (0.3 * t))))
      (300*exp 1.2) (4:ℝ) := by
  convert ((hasDerivAt_const (4:ℝ) (1000 : ℝ)).mul (((hasDerivAt_const (4:ℝ) (0.3 : ℝ)).mul (hasDerivAt_id' (4:ℝ))).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example77 (x : ℝ) (h1 : (((x ^ 3) + (3 * x)) - 4) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (((t ^ 3) + (3 * t)) - 4)))
      ((3*x^2+3)/(x^3+3*x-4)) x := by
  convert (((((hasDerivAt_id' x).pow 3).add ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))).sub (hasDerivAt_const x (4 : ℝ))).log h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example78 (x : ℝ) (h1 : ((2 * x) + 1) ≠ 0) (h2 : (((x ^ 2) * (sin x)) / ((2 * x) + 1)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (((t ^ 2) * (sin t)) / ((2 * t) + 1))))
      ((((((2 * x^1 * 1) * (sin x) + (x ^ 2) * (cos x * 1)) * ((2 * x) + 1) - ((x ^ 2) * (sin x)) * ((0 * x + 2 * 1) + 0)) / ((2 * x) + 1)^2) / (((x ^ 2) * (sin x)) / ((2 * x) + 1)))) x := by
  convert (((((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).sin)).div (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))) h1).log h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint52 (x : ℝ) (h1 : (((3 * x) + 2) ^ 5) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (((3 * t) + 2) ^ 5)))
      ((5*(3*x+2)^4*3)/(3*x+2)^5) x := by
  convert (((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (2 : ℝ))).pow 5).log h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example79 (x : ℝ) (h2 : ((3 * x) + 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((3 : ℝ) ^ (t : ℝ)) / ((3 * t) + 2)))
      (((3:ℝ)^x*log 3*(3*x+2)-(3:ℝ)^x*3)/(3*x+2)^2) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).rpow (hasDerivAt_id' x) (by norm_num)).div (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (2 : ℝ))) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint53 :
    HasDerivAt (fun t : ℝ => ((3 : ℝ) ^ (t : ℝ)))
      (log 3*(3:ℝ)^(2:ℝ)) (2:ℝ) := by
  convert ((hasDerivAt_const (2:ℝ) (3 : ℝ)).rpow (hasDerivAt_id' (2:ℝ)) (show 0 < (3 : ℝ) by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example81 (x : ℝ) (h1 : cos x ≠ 0) (h2 : 0 < ((2 * (x ^ 4)) + 1)) :
    HasDerivAt (fun t : ℝ => (((2 * (t ^ 4)) + 1) ^ ((tan t) : ℝ)))
      (8*x^3*tan x*(2*x^4+1)^(tan x-1) + 1/cos x^2*(2*x^4+1)^tan x*log (2*x^4+1)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).add (hasDerivAt_const x (1 : ℝ))).rpow ((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x)) h2) using 1 <;>
    first | rfl | (norm_num <;> ring <;> simp)

theorem example82 (x : ℝ) (h1 : ((2 * x) + 1) ≠ 0) (h2 : ((exp x) * ((sin x) ^ 3)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * (sqrt ((2 * t) + 1))) / ((exp t) * ((sin t) ^ 3))))
      ((((1 * (sqrt ((2 * x) + 1)) + x * (((0 * x + 2 * 1) + 0) / (2 * √(((2 * x) + 1))))) * ((exp x) * ((sin x) ^ 3)) - (x * (sqrt ((2 * x) + 1))) * ((exp x * 1) * ((sin x) ^ 3) + (exp x) * (3 * (sin x)^2 * (cos x * 1)))) / ((exp x) * ((sin x) ^ 3))^2)) x := by
  convert (((hasDerivAt_id' x).mul ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))).sqrt h1)).div (((hasDerivAt_id' x).exp).mul (((hasDerivAt_id' x).sin).pow 3)) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint54 (x : ℝ) (h1 : 0 < x) :
    HasDerivAt (fun t : ℝ => (t ^ (t : ℝ)))
      (x*x^(x-1)+x^x*log x) x := by
  convert ((hasDerivAt_id' x).rpow (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint55 (x : ℝ) (h1 : cos x ≠ 0) (h2 : 0 < (tan x)) :
    HasDerivAt (fun t : ℝ => ((tan t) ^ (π : ℝ)))
      (1/cos x^2*π*(tan x)^(π-1)) x := by
  exact (Real.hasDerivAt_tan h1).rpow_const (p := π) (Or.inl h2.ne')



theorem example76Ratio (t : ℝ) :
    deriv (fun s : ℝ => 1000*exp (0.3*s)) t / (1000*exp (0.3*t)) = 0.3 := by
  rw [(example76 t).deriv]
  have hp := Real.exp_pos (0.3*t)
  field_simp
  <;> ring

theorem example80 : HasDerivAt (fun t : ℝ => log (3*t+1)/log 2) (3/4/log 2) 1 := by
  apply HasDerivAt.div_const
  have h : HasDerivAt (fun t : ℝ => 3*t+1) 3 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).const_mul 3).add_const 1
  convert h.log (by norm_num) using 1 <;> norm_num

theorem example83 (x r : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^r) (r*x^(r-1)) x := by
  simpa using (hasDerivAt_id' x).rpow_const (p := r) (Or.inl hx.ne')

theorem exercise331 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) * (exp t)))
      ((2*x+x^2)*exp x) x := by
  convert (((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise332 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((exp (-t)) / t))
      ((-exp (-x)*x-exp (-x))/x^2) x := by
  convert ((((hasDerivAt_id' x).neg).exp).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise333 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (exp ((t ^ 3) * (log t))))
      (exp (x^3*log x)*(3*x^2*log x+x^3*(1/x))) x := by
  convert ((((hasDerivAt_id' x).pow 3).mul ((hasDerivAt_id' x).log h1)).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise334 (x : ℝ) (h1 : ((exp (2 * x)) + (2 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt ((exp (2 * t)) + (2 * t))))
      ((2*exp (2*x)+2)/(2*√(exp (2*x)+2*x))) x := by
  convert (((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).exp).add ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise335 (x : ℝ) (h1 : ((exp x) + (exp (-x))) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((exp t) - (exp (-t))) / ((exp t) + (exp (-t)))))
      (4*exp x*exp (-x)/(exp x+exp (-x))^2) x := by
  convert ((((hasDerivAt_id' x).exp).sub (((hasDerivAt_id' x).neg).exp)).div (((hasDerivAt_id' x).exp).add (((hasDerivAt_id' x).neg).exp)) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise336 (x : ℝ) (h3 : (log 10) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((10 : ℝ) ^ (t : ℝ)) / (log 10)))
      ((((0 * x * (10 : ℝ)^(x-1) + 1 * (10 : ℝ)^(x : ℝ) * log (10 : ℝ)) * (log 10) - ((10 : ℝ) ^ (x : ℝ)) * (0 / 10)) / (log 10)^2)) x := by
  convert (((hasDerivAt_const x (10 : ℝ)).rpow (hasDerivAt_id' x) (by norm_num)).div ((hasDerivAt_const x (10 : ℝ)).log (by norm_num)) h3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise337 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((2 : ℝ) ^ ((4 * t) : ℝ)) + (4 * (t ^ 2))))
      (4*(2:ℝ)^(4*x)*log 2+8*x) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).rpow ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x)) (by norm_num)).add ((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise338 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((3 : ℝ) ^ ((sin (3 * t)) : ℝ)))
      (3*cos (3*x)*(3:ℝ)^sin (3*x)*log 3) x := by
  convert ((hasDerivAt_const x (3 : ℝ)).rpow (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sin) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring <;> simp)

theorem exercise339 (x : ℝ) (h1 : 0 < x) :
    HasDerivAt (fun t : ℝ => ((t ^ (π : ℝ)) * (π ^ (t : ℝ))))
      (π*x^(π-1)*π^x+x^π*π^x*log π) x := by
  convert (((hasDerivAt_id' x).rpow (hasDerivAt_const x (π : ℝ)) h1).mul ((hasDerivAt_const x (π : ℝ)).rpow (hasDerivAt_id' x) Real.pi_pos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise340 (x : ℝ) (h1 : ((4 * (x ^ 3)) + x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((4 * (t ^ 3)) + t)))
      ((12*x^2+1)/(4*x^3+x)) x := by
  convert ((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).add (hasDerivAt_id' x)).log h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise341 (x : ℝ) (h1 : ((5 * x) - 7) ≠ 0) (h2 : (sqrt ((5 * x) - 7)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (sqrt ((5 * t) - 7))))
      (5/(2*√(5*x-7))/√(5*x-7)) x := by
  convert (((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (7 : ℝ))).sqrt h1).log h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise342 (x : ℝ) (h1 : (9 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) * (log (9 * t))))
      (2*x*log (9*x)+x^2*(9/(9*x))) x := by
  convert (((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_const x (9 : ℝ)).mul (hasDerivAt_id' x)).log h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise343 (x : ℝ) (h1 : (cos x) ≠ 0) (h2 : (1 / (cos x)) ≠ 0)  (h4 : (log 10) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (1 / (cos t))) / (log 10)))
      ((((((0 * (cos x) - 1 * (-sin x * 1)) / (cos x)^2) / (1 / (cos x))) * (log 10) - (log (1 / (cos x))) * (0 / 10)) / (log 10)^2)) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).cos) h1).log h2).div ((hasDerivAt_const x (10 : ℝ)).log (by norm_num)) h4) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise344 (x : ℝ) (h1 : (((6 * (x ^ 4)) + 3) ^ 5) ≠ 0)  (h3 : (log 7) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (((6 * (t ^ 4)) + 3) ^ 5)) / (log 7)))
      (((((5 * ((6 * (x ^ 4)) + 3)^4 * ((0 * (x ^ 4) + 6 * (4 * x^3 * 1)) + 0)) / (((6 * (x ^ 4)) + 3) ^ 5)) * (log 7) - (log (((6 * (x ^ 4)) + 3) ^ 5)) * (0 / 7)) / (log 7)^2)) x := by
  convert ((((((hasDerivAt_const x (6 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).add (hasDerivAt_const x (3 : ℝ))).pow 5).log h1).div ((hasDerivAt_const x (7 : ℝ)).log (by norm_num)) h3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise345 (x : ℝ) (h3 : ((7 : ℝ) ^ (((x ^ 2) - 4) : ℝ)) ≠ 0)  (h5 : (log 3) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((2 : ℝ) ^ (t : ℝ)) * ((log ((7 : ℝ) ^ (((t ^ 2) - 4) : ℝ))) / (log 3))))
      (((0 * x * (2 : ℝ)^(x-1) + 1 * (2 : ℝ)^(x : ℝ) * log (2 : ℝ)) * ((log ((7 : ℝ) ^ (((x ^ 2) - 4) : ℝ))) / (log 3)) + ((2 : ℝ) ^ (x : ℝ)) * ((((0 * ((x ^ 2) - 4) * (7 : ℝ)^(((x ^ 2) - 4)-1) + ((2 * x^1 * 1) - 0) * (7 : ℝ)^(((x ^ 2) - 4) : ℝ) * log (7 : ℝ)) / ((7 : ℝ) ^ (((x ^ 2) - 4) : ℝ))) * (log 3) - (log ((7 : ℝ) ^ (((x ^ 2) - 4) : ℝ))) * (0 / 3)) / (log 3)^2))) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).rpow (hasDerivAt_id' x) (by norm_num)).mul ((((hasDerivAt_const x (7 : ℝ)).rpow (((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (4 : ℝ))) (by norm_num)).log h3).div ((hasDerivAt_const x (3 : ℝ)).log (by norm_num)) h5)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise346 (x : ℝ) (h1 : x ≠ 0) (h2 : 0 < x) :
    HasDerivAt (fun t : ℝ => (t ^ ((sqrt t) : ℝ)))
      (√x*x^(√x-1)+1/(2*√x)*x^√x*log x) x := by
  convert ((hasDerivAt_id' x).rpow ((hasDerivAt_id' x).sqrt h1) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise347 (x : ℝ) (h1 : 0 < (sin (2 * x))) :
    HasDerivAt (fun t : ℝ => ((sin (2 * t)) ^ ((4 * t) : ℝ)))
      (2*cos (2*x)*(4*x)*sin (2*x)^(4*x-1)+4*sin (2*x)^(4*x)*log (sin (2*x))) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).sin).rpow ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x)) h1) using 1 <;>
    first | rfl | (norm_num <;> ring <;> simp)

theorem exercise348 (x : ℝ) (h1 : x ≠ 0) (h2 : 0 < (log x)) :
    HasDerivAt (fun t : ℝ => ((log t) ^ ((log t) : ℝ)))
      (1/x*log x*log x^(log x-1) + 1/x*log x^log x*log (log x)) x := by
  convert (((hasDerivAt_id' x).log h1).rpow ((hasDerivAt_id' x).log h1) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise349 (x : ℝ) (h1 : x ≠ 0)  (h3 : (log 2) ≠ 0) (h4 : 0 < x) :
    HasDerivAt (fun t : ℝ => (t ^ (((log t) / (log 2)) : ℝ)))
      ((1 * ((log x) / (log 2)) * x^(((log x) / (log 2))-1) + (((1 / x) * (log 2) - (log x) * (0 / 2)) / (log 2)^2) * x^(((log x) / (log 2)) : ℝ) * log x)) x := by
  convert ((hasDerivAt_id' x).rpow (((hasDerivAt_id' x).log h1).div ((hasDerivAt_const x (2 : ℝ)).log (by norm_num)) h3) h4) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise350 (x : ℝ) (h1 : x ≠ 0) (h2 : 0 < ((x ^ 2) - 1)) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) - 1) ^ ((log t) : ℝ)))
      (2*x*log x*(x^2-1)^(log x-1)+1/x*(x^2-1)^log x*log (x^2-1)) x := by
  convert ((((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (1 : ℝ))).rpow ((hasDerivAt_id' x).log h1) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise351 (x : ℝ) (h1 : (sin x) ≠ 0) (h2 : 0 < x) :
    HasDerivAt (fun t : ℝ => (t ^ (((cos t) / (sin t)) : ℝ)))
      ((1 * ((cos x) / (sin x)) * x^(((cos x) / (sin x))-1) + (((-sin x * 1) * (sin x) - (cos x) * (cos x * 1)) / (sin x)^2) * x^(((cos x) / (sin x)) : ℝ) * log x)) x := by
  convert ((hasDerivAt_id' x).rpow (((hasDerivAt_id' x).cos).div ((hasDerivAt_id' x).sin) h1) h2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise352 (x : ℝ) (h2 : 0 < ((x ^ 2) - 4)) (h3 : (((x ^ 2) - 4) ^ ((1 / 3) : ℝ)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t + 11) / (((t ^ 2) - 4) ^ ((1 / 3) : ℝ))))
      ((((1 + 0) * (((x ^ 2) - 4) ^ ((1 / 3) : ℝ)) - (x + 11) * (((2 * x^1 * 1) - 0) * (1 / 3) * ((x ^ 2) - 4)^(((1:ℝ) / 3)-1) + ((0 * 3 - 1 * 0) / 3^2) * ((x ^ 2) - 4)^((1 / 3) : ℝ) * log ((x ^ 2) - 4))) / (((x ^ 2) - 4) ^ ((1 / 3) : ℝ))^2)) x := by
  convert (((hasDerivAt_id' x).add (hasDerivAt_const x (11 : ℝ))).div ((((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (4 : ℝ))).rpow ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) h2) h3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise353 (x : ℝ) (h2 : 0 < x)  (h4 : 0 < ((x ^ 2) + 3)) :
    HasDerivAt (fun t : ℝ => (((t ^ (((-1) / 2) : ℝ)) * (((t ^ 2) + 3) ^ ((2 / 3) : ℝ))) * (((3 * t) - 4) ^ 4)))
      ((((1 * ((-1) / 2) * x^(((-1:ℝ) / 2)-1) + (((-0) * 2 - (-1) * 0) / 2^2) * x^(((-1) / 2) : ℝ) * log x) * (((x ^ 2) + 3) ^ ((2 / 3) : ℝ)) + (x ^ (((-1) / 2) : ℝ)) * (((2 * x^1 * 1) + 0) * (2 / 3) * ((x ^ 2) + 3)^(((2:ℝ) / 3)-1) + ((0 * 3 - 2 * 0) / 3^2) * ((x ^ 2) + 3)^((2 / 3) : ℝ) * log ((x ^ 2) + 3))) * (((3 * x) - 4) ^ 4) + ((x ^ (((-1) / 2) : ℝ)) * (((x ^ 2) + 3) ^ ((2 / 3) : ℝ))) * (4 * ((3 * x) - 4)^3 * ((0 * x + 3 * 1) - 0)))) x := by
  convert ((((hasDerivAt_id' x).rpow (((hasDerivAt_const x (1 : ℝ)).neg).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) h2).mul ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (3 : ℝ))).rpow ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) h4)).mul ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (4 : ℝ))).pow 4)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise354 :
    HasDerivAt (fun t : ℝ => ((4 * t) * (exp ((t ^ 2) - 1))))
      (12) (-1:ℝ) := by
  convert (((hasDerivAt_const (-1:ℝ) (4 : ℝ)).mul (hasDerivAt_id' (-1:ℝ))).mul ((((hasDerivAt_id' (-1:ℝ)).pow 2).sub (hasDerivAt_const (-1:ℝ) (1 : ℝ))).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise355 :
    HasDerivAt (fun t : ℝ => (t * ((5 : ℝ) ^ (t : ℝ))))
      (5+5*log 5) (1:ℝ) := by
  convert ((hasDerivAt_id' (1:ℝ)).mul ((hasDerivAt_const (1:ℝ) (5 : ℝ)).rpow (hasDerivAt_id' (1:ℝ)) (show 0 < (5 : ℝ) by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise354Line (t : ℝ) :
    4*(-1)*exp ((-1)^2-1)+12*(t+1) = 12*t+8 := by norm_num; ring

theorem exercise355Normal (t : ℝ) :
    (5+5*log 5)*(-1/(5+5*log 5)) = -1 ∧
    5+(-1/(5+5*log 5))*(t-1) = 5-(t-1)/(5+5*log 5) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<5)
  constructor <;> field_simp <;> ring



theorem implicitZero {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a)
    (curve : ∀ᶠ t in 𝓝 a, f t = 0) : d = 0 := by
  have hc : HasDerivAt f 0 a := (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq curve
  exact h.unique hc

theorem exercise356 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) (h1 : (y x) ≠ 0)
    (curve : ∀ᶠ t in 𝓝 x, (((((t ^ 3) - (t * (log (y t)))) + ((y t) ^ 3)) - (2 * t)) - 5) = 0) :
    3*x^2-log (y x)-x*(m/y x)+3*y x^2*m = 2 := by
  have h : HasDerivAt (fun t : ℝ => (((((t ^ 3) - (t * (log (y t)))) + ((y t) ^ 3)) - (2 * t)) - 5))
      ((((((3 * x^2 * 1) - (1 * (log (y x)) + x * (m / (y x)))) + (3 * (y x)^2 * m)) - (0 * x + 2 * 1)) - 0)) x := by
    convert ((((((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_id' x).mul (hy.log h1))).add (hy.pow 3)).sub ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).sub (hasDerivAt_const x (5 : ℝ))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  linarith only [e]

theorem exercise356Line (m : ℝ) (e : 3*2^2-log 1-2*(m/1)+3*1^2*m = 2) :
    m = -10 ∧ ∀ t : ℝ, 1+m*(t-2) = 21-10*t := by
  rw [Real.log_one] at e
  have h : m = -10 := by linarith
  exact ⟨h,by intro t; rw [h]; ring⟩

theorem exercise357 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^(1/t)) (x^(1/x)*(1-log x)/x^2) x := by
  have i := hasDerivAt_id' x
  have h := i.rpow ((hasDerivAt_const x (1:ℝ)).div i hx.ne') hx
  convert h using 1 <;> first | rfl | skip
  all_goals
    simp only [Pi.div_apply,Real.rpow_sub_one hx.ne']
    field_simp
    <;> ring

theorem exercise357Signs (x : ℝ) (hx : 0 < x) :
    let v := x^(1/x)*(1-log x)/x^2
    (v = 0 ↔ x = exp 1) ∧ (0 < v ↔ x < exp 1) ∧ (v < 0 ↔ exp 1 < x) := by
  have hp := Real.rpow_pos_of_pos hx (1/x)
  have h := Real.exp_log hx
  dsimp only
  rw [div_eq_zero_iff, mul_eq_zero, div_pos_iff_of_pos_right (sq_pos_of_pos hx),
    div_lt_iff₀ (sq_pos_of_pos hx), zero_mul, mul_pos_iff_of_pos_left hp,
    show x^(1/x)*(1-log x) < 0 ↔ 1-log x < 0 by
      constructor
      · intro l
        by_contra! h'
        exact l.not_ge (mul_nonneg hp.le h')
      · exact fun l => mul_neg_of_pos_of_neg hp l,sub_pos,sub_neg,sub_eq_zero]
  simp only [hp.ne',ne_of_gt (sq_pos_of_pos hx),false_or,or_false]
  rw [Real.log_lt_iff_lt_exp hx,Real.lt_log_iff_exp_lt hx]
  have e : 1 = log x ↔ x = exp 1 := by
    constructor
    · intro a
      rw [a,h]
    · intro a
      rw [a,Real.log_exp]
  simp [e]

theorem exercise358 (x : ℝ) (h1 : (exp x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((sin t) / (exp t)))
      ((cos x*exp x-sin x*exp x)/(exp x)^2) x := by
  convert (((hasDerivAt_id' x).sin).div ((hasDerivAt_id' x).exp) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

def current (t : ℝ) := sin t / exp t

theorem exercise358Table :
    current 0 = 0 ∧ current (π/2) = 1/exp (π/2) ∧ current π = 0 ∧
    current (3*π/2) = -1/exp (3*π/2) ∧ current (2*π) = 0 ∧
    current (5*π/2) = 1/exp (5*π/2) ∧ current (3*π) = 0 ∧
    current (7*π/2) = -1/exp (7*π/2) ∧ current (4*π) = 0 := by
  have a : sin (3*π/2) = -1 := by rw [show 3*π/2 = π/2+π by ring,Real.sin_add_pi]; simp
  have b : sin (5*π/2) = 1 := by rw [show 5*π/2 = π/2+2*π by ring,Real.sin_add_two_pi]; simp
  have c : sin (7*π/2) = -1 := by rw [show 7*π/2 = 3*π/2+2*π by ring,Real.sin_add_two_pi,a]
  have d : sin (3*π) = 0 := by rw [show 3*π = π+2*π by ring,Real.sin_add_two_pi]; simp
  have e : sin (4*π) = 0 := by rw [show 4*π = 2*π+2*π by ring,Real.sin_add_two_pi]; simp
  simp [current,a,b,c,d,e,neg_div]

theorem exercise358Horizontal (x : ℝ) :
    deriv current x = 0 ↔ cos x = sin x := by
  unfold current
  rw [(exercise358 x (Real.exp_pos x).ne').deriv, ← sub_mul]
  simp [Real.exp_ne_zero, sub_eq_zero]

theorem exercise359 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (500000 * (exp (0.05 * t))))
      (25000*exp (0.05*x)) x := by
  convert ((hasDerivAt_const x (500000 : ℝ)).mul (((hasDerivAt_const x (0.05 : ℝ)).mul (hasDerivAt_id' x)).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise359Ten :
    HasDerivAt (fun t : ℝ => (500000 * (exp (0.05 * t))))
      (25000*exp 0.5) (10:ℝ) := by
  convert ((hasDerivAt_const (10:ℝ) (500000 : ℝ)).mul (((hasDerivAt_const (10:ℝ) (0.05 : ℝ)).mul (hasDerivAt_id' (10:ℝ))).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise360 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (9 * (exp (((-(log 2)) * t) / 12))))
      (9*exp (-log 2*x/12)*(-log 2/12)) x := by
  convert ((hasDerivAt_const x (9 : ℝ)).mul ((((((hasDerivAt_const x (2 : ℝ)).log (by norm_num)).neg).mul (hasDerivAt_id' x)).div (hasDerivAt_const x (12 : ℝ)) (by norm_num)).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise360Four :
    HasDerivAt (fun t : ℝ => (9 * (exp (((-(log 2)) * t) / 12))))
      (9*exp (-log 2*4/12)*(-log 2/12)) (4:ℝ) := by
  convert ((hasDerivAt_const (4:ℝ) (9 : ℝ)).mul ((((((hasDerivAt_const (4:ℝ) (2 : ℝ)).log (show 2 ≠ 0 by norm_num)).neg).mul (hasDerivAt_id' (4:ℝ))).div (hasDerivAt_const (4:ℝ) (12 : ℝ)) (show 12 ≠ 0 by norm_num)).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise361 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (5.3 * (exp ((0.093 * (t ^ 2)) - (0.87 * t)))))
      (5.3*exp (0.093*x^2-0.87*x)*(0.186*x-0.87)) x := by
  convert ((hasDerivAt_const x (5.3 : ℝ)).mul ((((hasDerivAt_const x (0.093 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).sub ((hasDerivAt_const x (0.87 : ℝ)).mul (hasDerivAt_id' x))).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise361Values :
    5.3*exp (0.093*0^2-0.87*0) = 5.3 ∧
    5.3*exp (0.093*4^2-0.87*4) = 5.3*exp (-1.992) ∧
    5.3*exp (0.093*0^2-0.87*0)*(0.186*0-0.87) = -4.611 ∧
    5.3*exp (0.093*3^2-0.87*3)*(0.186*3-0.87) = -1.6536*exp (-1.773) := by
  norm_num <;> ring

def gompertz (a b c t : ℝ) := a*exp (-b*exp (-c*t))

theorem exercise362 (a b c x : ℝ) (ha : a ≠ 0) :
    100*deriv (gompertz a b c) x / gompertz a b c x = 100*b*c*exp (-c*x) := by
  have h := ((((hasDerivAt_id' x).const_mul (-c)).exp.const_mul (-b)).exp.const_mul a)
  unfold gompertz
  rw [h.deriv]
  have e := Real.exp_ne_zero (-b*exp (-c*x))
  field_simp
  <;> ring

theorem exercise362Value :
    100*deriv (gompertz 204 0.0198 0.15) 20 / gompertz 204 0.0198 0.15 20 =
      0.297*exp (-3) := by
  rw [exercise362 _ _ _ _ (by norm_num)]
  norm_num <;> ring

/-- Least squares in log population, centered at 1825. -/
def meanLog : ℝ := (log 33131+log 60515+log 96373+log 123706+log 202300+log 312710+log 515547+log 813669)/8
def growth : ℝ :=
  ((-35)*log 33131+(-25)*log 60515+(-15)*log 96373+(-5)*log 123706+(5)*log 202300+(15)*log 312710+(25)*log 515547+(35)*log 813669)/4200

def logLoss (a b : ℝ) :=
  (a+b*(-35)-log 33131)^2 +
  (a+b*(-25)-log 60515)^2 +
  (a+b*(-15)-log 96373)^2 +
  (a+b*(-5)-log 123706)^2 +
  (a+b*(5)-log 202300)^2 +
  (a+b*(15)-log 312710)^2 +
  (a+b*(25)-log 515547)^2 +
  (a+b*(35)-log 813669)^2

set_option maxHeartbeats 1500000 in
theorem exercise363 (a b : ℝ) : logLoss meanLog growth ≤ logLoss a b := by
  have e : logLoss a b - logLoss meanLog growth =
      8*(a-meanLog)^2+4200*(b-growth)^2 := by
    unfold logLoss meanLog growth
    ring
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ 8*(a-meanLog)^2+4200*(b-growth)^2))

def population (t : ℝ) := exp (meanLog+growth*(t-35))

theorem exercise363Model (t : ℝ) :
    population t = exp (meanLog-35*growth)*(exp growth)^t := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
  unfold population
  congr 1
  ring

theorem exercise364 (t : ℝ) : HasDerivAt population (population t*growth) t := by
  unfold population
  simpa using ((((hasDerivAt_id' t).sub_const 35).const_mul growth).const_add meanLog).exp

theorem exercise365 (t : ℝ) : HasDerivAt (deriv population) (population t*growth^2) t := by
  rw [show deriv population = fun t => population t*growth from funext (fun t => (exercise364 t).deriv)]
  simpa only [sq,mul_assoc] using (exercise364 t).mul_const growth

theorem exercise366 : population (2010-1790) = exp (meanLog+185*growth) := by
  unfold population
  congr 1
  ring

theorem exercise366Extrapolation (c : ℝ) :
    ∃ f : ℝ → ℝ, (∀ t, t ≤ 70 → f t = population t) ∧ f 220 = c :=
  ⟨fun t => if t ≤ 70 then population t else c, fun _ h => if_pos h, by norm_num⟩

/-- Inside (-2,2), the signed cube root is the negative of a positive root. -/
theorem exercise352Negative (x : ℝ) (hx : x^2 < 4) :
    HasDerivAt (fun t : ℝ => (t+11)/(-((4-t^2)^((1:ℝ)/3))))
      ((-((4-x^2)^((1:ℝ)/3)) - (x+11)*((2*x)*((1:ℝ)/3)*(4-x^2)^((1:ℝ)/3-1))) /
        (-((4-x^2)^((1:ℝ)/3)))^2) x := by
  have h : HasDerivAt (fun t : ℝ => 4-t^2) (-2*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_sub 4 using 1 <;> first | rfl | (norm_num <;> ring)
  have p := sub_pos.mpr hx
  have s := (h.rpow_const (p := (1:ℝ)/3) (Or.inl p.ne')).neg
  have d : HasDerivAt (fun t : ℝ => -((4-t^2)^((1:ℝ)/3)))
      (2*x*((1:ℝ)/3)*(4-x^2)^((1:ℝ)/3-1)) x := by
    convert s using 1 <;> first | rfl | ring
  have nz : -((4-x^2)^((1:ℝ)/3)) ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos p _).ne'
  convert ((hasDerivAt_id' x).add_const 11).div d nz using 1 <;> first | rfl | ring

end PhysicsDegree.Derivatives.Exponential
end
