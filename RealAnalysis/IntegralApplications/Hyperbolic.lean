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
namespace PhysicsDegree.IntegralApplications.Hyperbolic

open Real Set

theorem exercise377 (x : ℝ) :
    cosh x+sinh x = exp x ∧ cosh x-sinh x = exp (-x) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

theorem exercise378 (x : ℝ) : HasDerivAt sinh (cosh x) x ∧ HasDerivAt cosh (sinh x) x :=
  ⟨Real.hasDerivAt_sinh x,Real.hasDerivAt_cosh x⟩

theorem exercise379 : deriv (deriv cosh) = cosh ∧ deriv (deriv sinh) = sinh := by
  rw [Real.deriv_cosh,Real.deriv_sinh,Real.deriv_cosh]
  exact ⟨rfl,rfl⟩

theorem tanhD (x : ℝ) : HasDerivAt tanh (1/cosh x^2) x := by
  have he : tanh = fun t => sinh t/cosh t := by funext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [he]
  apply ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
  rw [← sq,← sq,Real.cosh_sq_sub_sinh_sq]

theorem exercise380 (x : ℝ) : deriv tanh x = (1/cosh x)^2 := by
  rw [(tanhD x).deriv,div_pow,one_pow]

theorem exercise381 (x : ℝ) : cosh x^2+sinh x^2 = cosh (2*x) := by
  rw [two_mul,Real.cosh_add]
  ring

theorem exercise382 (x : ℝ) : sinh (2*x) = 2*sinh x*cosh x := by
  rw [two_mul,Real.sinh_add]
  ring

theorem exercise383 (x y : ℝ) : sinh (x+y) = sinh x*cosh y+cosh x*sinh y := by
  simp only [Real.sinh_eq,Real.cosh_eq,neg_add,Real.exp_add]
  ring

theorem exercise384 (x y : ℝ) : cosh (x+y) = cosh x*cosh y+sinh x*sinh y :=
  Real.cosh_add _ _

theorem example47A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sinh (t ^ 2)))
      (2*x*cosh (x^2)) x := by
  convert (((hasDerivAt_id' x).pow 2).sinh) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example47B (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((cosh t) ^ 2))
      (2*cosh x*sinh x) x := by
  convert (((hasDerivAt_id' x).cosh).pow 2) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem tanhChain {f : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => tanh (f t)) (1/cosh (f x)^2*v) x :=
  (tanhD (f x)).comp x h

set_option maxHeartbeats 1000000 in
theorem checkpoint47A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (tanh ((t ^ 2) + (3 * t))))
      ((2*x+3)/cosh (x^2+3*x)^2) x := by
  have h := ((hasDerivAt_id' x).pow 2).add ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))
  have d : HasDerivAt (fun t : ℝ => t^2+3*t) (2*x+3) x := by
    apply h.congr_deriv
    norm_num <;> ring
  apply (tanhChain d).congr_deriv
  ring

theorem checkpoint47B (x : ℝ) (h1 : ((sinh x) ^ 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / ((sinh t) ^ 2)))
      (-2*cosh x/sinh x^3) x := by
  have h : sinh x ≠ 0 := by intro e; simp [e] at h1
  convert ((hasDerivAt_const x (1 : ℝ)).div (((hasDerivAt_id' x).sinh).pow 2) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example48A (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sinh (t ^ 2)) / 2))
      (x*cosh (x^2)) x := by
  convert ((((hasDerivAt_id' x).pow 2).sinh).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example48B (x : ℝ) (h1 : (cosh x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (cosh t)))
      (tanh x) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  convert (((hasDerivAt_id' x).cosh).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint48A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sinh t) ^ 4) / 4))
      (sinh x^3*cosh x) x := by
  convert ((((hasDerivAt_id' x).sinh).pow 4).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint48B (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((tanh (3 * t)) / 3))
      (1/cosh (3*x)^2) x := by
  convert (((tanhD (3 * x)).comp x ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise385 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (cosh ((3 * t) + 1)))
      (3*sinh (3*x+1)) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))).cosh) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise386 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sinh (t ^ 2)))
      (2*x*cosh (x^2)) x := by
  convert (((hasDerivAt_id' x).pow 2).sinh) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise387 (x : ℝ) (h1 : (cosh x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (cosh t)))
      (-sinh x/cosh x^2) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).cosh) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise388 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (sinh (log t)))
      (cosh (log x)/x) x := by
  convert (((hasDerivAt_id' x).log h1).sinh) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise389 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((cosh t) ^ 2) + ((sinh t) ^ 2)))
      (4*cosh x*sinh x) x := by
  convert ((((hasDerivAt_id' x).cosh).pow 2).add (((hasDerivAt_id' x).sinh).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise390 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((cosh t) ^ 2) - ((sinh t) ^ 2)))
      (0) x := by
  convert ((((hasDerivAt_id' x).cosh).pow 2).sub (((hasDerivAt_id' x).sinh).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

set_option maxHeartbeats 1000000 in
theorem exercise391 (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (tanh (sqrt ((t ^ 2) + 1))))
      (x/(√(x^2+1)*cosh (√(x^2+1))^2)) x := by
  have h := (((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt h1
  have d : HasDerivAt (fun t : ℝ => √(t^2+1)) (x/√(x^2+1)) x := by
    apply h.congr_deriv
    norm_num <;> ring
  apply (tanhChain d).congr_deriv
  ring

theorem exercise392 (x : ℝ) (h1 : (1 - (tanh x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((1 + (tanh t)) / (1 - (tanh t))))
      (2/(cosh x^2*(1-tanh x)^2)) x := by
  apply (((hasDerivAt_const x (1:ℝ)).add (tanhD x)).div ((hasDerivAt_const x (1:ℝ)).sub (tanhD x)) h1).congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply]
  have hc := Real.cosh_pos x
  field_simp <;> ring

theorem exercise393 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sinh t) ^ 6))
      (6*sinh x^5*cosh x) x := by
  convert (((hasDerivAt_id' x).sinh).pow 6) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise394 (x : ℝ) (h1 : (cosh x) ≠ 0) (h2 : ((1 / (cosh x)) + (tanh x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((1 / (cosh t)) + (tanh t))))
      ((-sinh x/cosh x^2+1/cosh x^2)/(1/cosh x+tanh x)) x := by
  apply ((((hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_cosh x) h1).add (tanhD x)).log h2).congr_deriv
  simp only [Pi.add_apply, Pi.div_apply, zero_mul, one_mul, zero_sub, neg_div]

theorem exercise395 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sinh ((2 * t) + 1)) / 2))
      (cosh (2*x+1)) x := by
  convert (((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))).sinh).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise396 (x : ℝ) (h1 : (cosh ((3 * x) + 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((log (cosh ((3 * t) + 2))) / 3))
      (tanh (3*x+2)) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  convert ((((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (2 : ℝ))).cosh).log h1).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise397 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sinh (t ^ 2)) / 2))
      (x*cosh (x^2)) x := by
  convert ((((hasDerivAt_id' x).pow 2).sinh).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise398 (x : ℝ) (h1 : (cosh (x ^ 4)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((3 * (log (cosh (t ^ 4)))) / 4))
      (3*x^3*tanh (x^4)) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  convert (((hasDerivAt_const x (3 : ℝ)).mul ((((hasDerivAt_id' x).pow 4).cosh).log h1)).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise399 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((cosh t) ^ 3) / 3))
      (cosh x^2*sinh x) x := by
  convert ((((hasDerivAt_id' x).cosh).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise400 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((tanh t) ^ 3) / 3))
      (tanh x^2/cosh x^2) x := by
  convert ((((tanhD x).comp x (hasDerivAt_id' x)).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise401 (x : ℝ) (h1 : (1 + (cosh x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (1 + (cosh t))))
      (sinh x/(1+cosh x)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).cosh)).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise402 (x : ℝ) (h1 : (sinh x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (sinh t)))
      (cosh x/sinh x) x := by
  convert (((hasDerivAt_id' x).sinh).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise403 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sinh t) + (cosh t)))
      (cosh x+sinh x) x := by
  convert (((hasDerivAt_id' x).sinh).add ((hasDerivAt_id' x).cosh)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise415 (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt ((t ^ 2) + 1)))
      (x/√(x^2+1)) x := by
  convert ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise432 (x : ℝ) (n : ℕ) :
    (cosh x+sinh x)^n = cosh (n*x)+sinh (n*x) := by
  rw [(exercise377 x).1,(exercise377 _).1,Real.exp_nat_mul]

theorem exercise404 (x : ℝ) (n : ℕ) (h : n ≠ 0) :
    HasDerivAt (fun t : ℝ => exp (n*t)/n) ((cosh x+sinh x)^n) x := by
  rw [exercise432,(exercise377 _).1]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h
  apply (((hasDerivAt_id' x).const_mul (n:ℝ)).exp.div_const _).congr_deriv
  field_simp

theorem exercise429 (x : ℝ) : HasDerivAt arsinh (1/√(1+x^2)) x := by
  rw [one_div]
  exact Real.hasDerivAt_arsinh x

theorem exercise430 (x : ℝ) (h : 1 < x) : HasDerivAt arcosh (1/√(x^2-1)) x := by
  rw [one_div]
  exact Real.hasDerivAt_arcosh h

theorem exercise431 (x : ℝ) (hx : 0 < x) (hk : x < 1) :
    HasDerivAt (fun t : ℝ => arcosh (1/t)) (-1/(x*√(1-x^2))) x := by
  have he : 1 < 1/x := (lt_div_iff₀ hx).mpr (by linarith)
  have hd := (exercise430 (1/x) he).comp x ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne')
  apply hd.congr_deriv
  have hp : 0 < 1-x^2 := by nlinarith
  rw [show (1/x)^2-1 = (1-x^2)/x^2 by field_simp <;> ring, Real.sqrt_div hp.le,Real.sqrt_sq hx.le]
  have := Real.sqrt_pos.mpr hp
  field_simp <;> ring

theorem exercise433 (x : ℝ) : arsinh x = log (x+√(1+x^2)) := rfl
theorem exercise434 (x : ℝ) (h : 1 ≤ x) : arcosh x = log (x+√(x^2-1)) := rfl

def inverseCoth (x : ℝ) := 1/2*log ((1+x)/(1-x))

theorem inverseCothD (x : ℝ) (h : 1-x ≠ 0) (k : 1+x ≠ 0) :
    HasDerivAt inverseCoth (1/(1-x^2)) x := by
  have d := (((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) h).log
    (div_ne_zero k h)
  apply (d.const_mul (1/2)).congr_deriv
  simp only [Pi.div_apply]
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  field_simp <;> ring

theorem artanhD (x : ℝ) (h : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt artanh (1/(1-x^2)) x := by
  apply (inverseCothD x (by linarith [h.2]) (by linarith [h.1])).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self ht)

theorem example49A (x : ℝ) :
    HasDerivAt (fun t : ℝ => arsinh (t/3)) (1/√(9+x^2)) x := by
  apply ((hasDerivAt_id' x).div_const 3).arsinh.congr_deriv
  simp only [smul_eq_mul,show 1+(x/3)^2 = (9+x^2)/9 by ring,Real.sqrt_div (show 0 ≤ 9+x^2 by positivity),
    show √(9:ℝ) = 3 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  field_simp

theorem example49B (x : ℝ) (h : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t => artanh t^2) (2*artanh x/(1-x^2)) x := by
  apply ((artanhD x h).pow 2).congr_deriv
  norm_num <;> ring

theorem checkpoint49A (x : ℝ) (h : 1 < 3*x) :
    HasDerivAt (fun t : ℝ => arcosh (3*t)) (3/√((3*x)^2-1)) x := by
  have hd := (exercise430 _ h).comp x ((hasDerivAt_id' x).const_mul 3)
  apply hd.congr_deriv
  ring

theorem checkpoint49B (x : ℝ) (h : 1 < |x|) :
    HasDerivAt (fun t => inverseCoth t^3) (3*inverseCoth x^2/(1-x^2)) x := by
  have a : 1-x ≠ 0 := by intro e; rw [← sub_eq_zero.mp e] at h; norm_num at h
  have b : 1+x ≠ 0 := by intro e; rw [show x = -1 by linarith] at h; norm_num at h
  apply ((inverseCothD x a b).pow 3).congr_deriv
  norm_num <;> ring

theorem example50A (x : ℝ) (h : 1 < 2*x) :
    HasDerivAt (fun t : ℝ => arcosh (2*t)/2) (1/√(4*x^2-1)) x := by
  have d := (exercise430 _ h).comp x ((hasDerivAt_id' x).const_mul 2)
  apply (d.div_const 2).congr_deriv
  ring_nf

theorem example50B (x : ℝ) (h : 0 < x) (k : 3*x < 1) :
    HasDerivAt (fun t : ℝ => -arcosh (1/(3*t))/2) (1/(2*x*√(1-9*x^2))) x := by
  have d := (exercise431 (3*x) (by positivity) k).comp x ((hasDerivAt_id' x).const_mul 3)
  apply (d.neg.div_const 2).congr_deriv
  rw [show (3*x)^2 = 9*x^2 by ring]
  ring

theorem checkpoint50A (x : ℝ) (hx : 2 < x) :
    HasDerivAt (fun t : ℝ => arcosh (t/2)) (1/√(x^2-4)) x := by
  have d := (exercise430 (x/2) (by linarith)).comp x ((hasDerivAt_id' x).div_const 2)
  apply d.congr_deriv
  have hp : 0 < x^2-4 := by nlinarith
  rw [show (x/2)^2-1 = (x^2-4)/4 by ring,Real.sqrt_div hp.le,
    show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  ring

theorem checkpoint50B (x : ℝ) (hx : x < 0) :
    HasDerivAt (fun t => -arcosh (1/exp t)) (1/√(1-exp (2*x))) x := by
  have d := (exercise431 (exp x) (exp_pos _) (Real.exp_lt_one_iff.mpr hx)).comp x (Real.hasDerivAt_exp x)
  apply d.neg.congr_deriv
  rw [two_mul,Real.exp_add,← sq]
  field_simp

theorem exercise405 (x : ℝ) (h : 4*x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t : ℝ => artanh (4*t)) (4/(1-16*x^2)) x := by
  have d := (artanhD _ h).comp x ((hasDerivAt_id' x).const_mul 4)
  apply d.congr_deriv
  ring_nf

theorem exercise406 (x : ℝ) :
    HasDerivAt (fun t : ℝ => arsinh (t^2)) (2*x/√(1+x^4)) x := by
  apply (hasDerivAt_pow 2 x).arsinh.congr_deriv
  simp only [smul_eq_mul]
  norm_num <;> ring_nf

theorem exercise407 (x : ℝ) :
    HasDerivAt (fun t => arsinh (cosh t)) (sinh x/√(1+cosh x^2)) x := by
  apply (Real.hasDerivAt_cosh x).arsinh.congr_deriv
  rw [smul_eq_mul]
  ring

theorem exercise408 (x : ℝ) (h : 1 < x^3) :
    HasDerivAt (fun t : ℝ => arcosh (t^3)) (3*x^2/√(x^6-1)) x := by
  have d := (exercise430 _ h).comp x (hasDerivAt_pow 3 x)
  apply d.congr_deriv
  norm_num <;> ring_nf

theorem exercise409 (x : ℝ) (h : cos x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t => artanh (cos t)) (-sin x/(1-cos x^2)) x := by
  have d := (artanhD _ h).comp x (Real.hasDerivAt_cos x)
  apply d.congr_deriv
  ring

theorem exercise410 (x : ℝ) : HasDerivAt (fun t => exp (arsinh t)) (exp (arsinh x)/√(1+x^2)) x := by
  apply (exercise429 x).exp.congr_deriv
  ring

theorem exercise411 (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) (h : artanh x ≠ 0) :
    HasDerivAt (fun t => log (artanh t)) (1/((1-x^2)*artanh x)) x := by
  apply ((artanhD x hx).log h).congr_deriv
  rw [div_div]

theorem exercise413 (x a : ℝ) (ha : a ≠ 0) (hu : a+x ≠ 0) (hv : a-x ≠ 0) :
    HasDerivAt (fun t => log ((a+t)/(a-t))/(2*a)) (1/(a^2-x^2)) x := by
  have d := (((hasDerivAt_id' x).const_add a).div ((hasDerivAt_id' x).const_sub a) hv).log (div_ne_zero hu hv)
  apply (d.div_const (2*a)).congr_deriv
  simp only [Pi.div_apply]
  rw [sq_sub_sq]
  field_simp <;> ring

theorem exercise412 (x : ℝ) (hu : 2+x ≠ 0) (hv : 2-x ≠ 0) :
    HasDerivAt (fun t : ℝ => log ((2+t)/(2-t))/4) (1/(4-x^2)) x := by
  have d := exercise413 x 2 (by norm_num) hu hv
  norm_num at d ⊢
  exact d

theorem exercise414 (x : ℝ) : HasDerivAt arsinh (1/√(x^2+1)) x := by
  rw [add_comm]
  exact exercise429 x

theorem exercise416 (x : ℝ) (hx : 0 < x) (hk : x < 1) :
    HasDerivAt (fun t : ℝ => arcosh (1/t)) (-1/(x*√(1-x^2))) x := exercise431 x hx hk

theorem exercise417 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => arcosh (exp t)) (exp x/√(exp (2*x)-1)) x := by
  have d := (exercise430 (exp x) (Real.one_lt_exp_iff.mpr hx)).comp x (Real.hasDerivAt_exp x)
  apply d.congr_deriv
  rw [two_mul,Real.exp_add,← sq]
  ring

theorem exercise418 (x : ℝ) (h : 1-x^2 ≠ 0) :
    HasDerivAt (fun t : ℝ => inverseCoth (t^2)) (-2*x/(x^4-1)) x := by
  have d := (inverseCothD (x^2) h (by positivity)).comp x (hasDerivAt_pow 2 x)
  apply d.congr_deriv
  rw [show 1-(x^2)^2 = -(x^4-1) by ring]
  rw [div_neg]
  norm_num <;> ring

theorem exercise419 (g t : ℝ) (hg : 0 ≤ g) :
    HasDerivAt (fun u => √g*tanh (√g*u)) (g-(√g*tanh (√g*t))^2) t := by
  have hd := (tanhD (√g*t)).comp t ((hasDerivAt_id' t).const_mul (√g))
  apply (hd.const_mul (√g)).congr_deriv
  rw [Real.tanh_eq_sinh_div_cosh,mul_pow,Real.sq_sqrt hg]
  have h := Real.cosh_pos (√g*t)
  field_simp
  <;> nlinarith [congrArg (fun z : ℝ => g*z) (Real.cosh_sq_sub_sinh_sq (√g*t)),Real.sq_sqrt hg]

theorem exercise420 (g v : ℝ) (hg : 0 < g) (hv : v^2 < g) :
    HasDerivAt (fun t => artanh (t/√g)/√g) (1/(g-v^2)) v := by
  have hp := Real.sqrt_pos.mpr hg
  have hs := Real.sq_sqrt hg.le
  have h : v/√g ∈ Ioo (-1:ℝ) 1 :=
    ⟨(lt_div_iff₀ hp).mpr (by nlinarith),(div_lt_iff₀ hp).mpr (by nlinarith)⟩
  have hd := (artanhD _ h).comp v ((hasDerivAt_id' v).div_const (√g))
  apply (hd.div_const (√g)).congr_deriv
  rw [div_pow,hs,show 1-v^2/g = (g-v^2)/g by field_simp]
  have hk := sub_pos.mpr hv
  field_simp
  <;> nlinarith

theorem exercise421 (g : ℝ) :
    (∫ t : ℝ in 0..12, √g*tanh (√g*t)) = log (cosh (√g*12)) := by
  have d (t : ℝ) : HasDerivAt (fun u => log (cosh (√g*u))) (√g*tanh (√g*t)) t := by
    apply (((hasDerivAt_id' t).const_mul (√g)).cosh.log (Real.cosh_pos _).ne').congr_deriv
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have h : Continuous (fun t : ℝ => √g*tanh (√g*t)) := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch := intros; exact (Real.cosh_pos _).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (h.intervalIntegrable _ _)]
  simp

theorem arcFactor (x : ℝ) : √(1+sinh x^2) = cosh x := by
  rw [show 1+sinh x^2 = cosh x^2 by linarith [Real.cosh_sq_sub_sinh_sq x],
    Real.sqrt_sq (Real.cosh_pos x).le]

theorem exercise422 (c x : ℝ) :
    HasDerivAt (fun t => sinh (c*t)) (c*√(1+sinh (c*x)^2)) x := by
  rw [arcFactor]
  apply ((hasDerivAt_id' x).const_mul c).sinh.congr_deriv
  ring

theorem exercise423 (c x : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun t => cosh (c*t)/c) (sinh (c*x)) x ∧ cosh (c*0)/c = 1/c := by
  refine ⟨?_,by simp⟩
  apply (((hasDerivAt_id' x).const_mul c).cosh.div_const c).congr_deriv
  field_simp

theorem exercise424 (c x : ℝ) (hc : 0 < c) : 1/c ≤ cosh (c*x)/c :=
  div_le_div_of_nonneg_right (Real.one_le_cosh _) hc.le

theorem cableSlope (a x b : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t => a*cosh (t/a)-b) (sinh (x/a)) x := by
  apply ((((hasDerivAt_id' x).div_const a).cosh.const_mul a).sub_const b).congr_deriv
  field_simp

theorem cableLength (a l r : ℝ) (ha : 0 < a) :
    (∫ x in l..r, √(1+sinh (x/a)^2)) = a*sinh (r/a)-a*sinh (l/a) := by
  simp_rw [arcFactor]
  have d (x : ℝ) : HasDerivAt (fun t => a*sinh (t/a)) (cosh (x/a)) x := by
    apply (((hasDerivAt_id' x).div_const a).sinh.const_mul a).congr_deriv
    field_simp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((show Continuous (fun t : ℝ => cosh (t/a)) by fun_prop).intervalIntegrable _ _)

theorem example51 : (∫ x : ℝ in (-15)..15, √(1+sinh (x/10)^2)) = 20*sinh (3/2) := by
  rw [cableLength _ _ _ (by norm_num),neg_div,Real.sinh_neg]
  norm_num <;> ring

theorem checkpoint51 : (∫ x : ℝ in (-20)..20, √(1+sinh (x/15)^2)) = 30*sinh (4/3) := by
  rw [cableLength _ _ _ (by norm_num),neg_div,Real.sinh_neg]
  norm_num <;> ring

theorem exercise425 : HasDerivAt (fun x : ℝ => 2*cosh (x/2)-1) (-sinh (1/2)) (-1) := by
  rw [← Real.sinh_neg,← neg_div]
  exact cableSlope 2 (-1) 1 (by norm_num)

theorem exercise426 : (∫ x : ℝ in (-2)..2, √(1+sinh (x/4)^2)) = 8*sinh (1/2) := by
  rw [cableLength _ _ _ (by norm_num),neg_div,Real.sinh_neg]
  norm_num <;> ring

theorem exercise428 (a l r : ℝ) (ha : 0 < a) (hr : l < r) :
    (∫ x in l..r, a*cosh (x/a))/(∫ x in l..r, √(1+sinh (x/a)^2)) = a := by
  rw [intervalIntegral.integral_const_mul]
  have h : 0 < ∫ x in l..r, cosh (x/a) := by
    have e := cableLength a l r ha
    simp_rw [arcFactor] at e
    rw [e,← mul_sub]
    exact mul_pos ha (sub_pos.mpr (Real.sinh_lt_sinh.mpr (div_lt_div_of_pos_right hr ha)))
  simp_rw [arcFactor]
  exact mul_div_cancel_right₀ _ h.ne'

theorem exercise427 (l r : ℝ) (hr : l < r) :
    (∫ x in l..r, 10*cosh (x/10))/(∫ x in l..r, √(1+sinh (x/10)^2)) = 10 :=
  exercise428 10 l r (by norm_num) hr

theorem exercise452 : (∫ x : ℝ in 0..2, √(1+sinh x^2)) = sinh 2 := by
  simpa using cableLength 1 0 2 one_pos

theorem catenoidIntegral :
    (∫ t : ℝ in (-1)..1, cosh t^2) = 1+sinh 2/2 := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => t/2+sinh (2*t)/4) (cosh x^2) x := by
    apply (((hasDerivAt_id' x).div_const 2).add
      (((hasDerivAt_id' x).const_mul 2).sinh.div_const 4)).congr_deriv
    linarith [exercise381 x,Real.cosh_sq_sub_sinh_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (fun t : ℝ => cosh t^2) by fun_prop).intervalIntegrable _ _)]
  rw [mul_neg_one,Real.sinh_neg,mul_one]
  ring

theorem exercise459 : (∫ t : ℝ in (-1)..1, π*cosh t^2) = π*(1+sinh 2/2) := by
  rw [intervalIntegral.integral_const_mul,catenoidIntegral]

theorem exercise460 : (∫ t : ℝ in (-1)..1, 2*π*cosh t*√(1+sinh t^2)) = 2*π*(1+sinh 2/2) := by
  simp_rw [arcFactor,mul_assoc (2*π),← sq]
  rw [intervalIntegral.integral_const_mul,catenoidIntegral]

end PhysicsDegree.IntegralApplications.Hyperbolic
end
