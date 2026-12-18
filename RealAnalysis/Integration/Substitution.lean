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
namespace PhysicsDegree.Integration.Substitution

open Real Set

/-- Substitution acts on a primitive by precomposition. -/
theorem law7 {F u : ℝ → ℝ} {x y z : ℝ}
    (h : HasDerivAt F y (u x)) (k : HasDerivAt u z x) :
    HasDerivAt (fun t => F (u t)) (y*z) x := h.comp x k

theorem law8 {a b : ℝ} {u v f : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, HasDerivAt u (v x) x)
    (k : ContinuousOn v (uIcc a b)) (g : ContinuousOn f (u '' uIcc a b)) :
    (∫ x in a..b, f (u x) * v x) = ∫ y in u a..u b, f y :=
  intervalIntegral.integral_comp_mul_deriv' h k g

theorem evaluate {a b : ℝ} {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x)
    (c : Continuous f) : (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (c.intervalIntegrable _ _)

theorem exercise254 {F u : ℝ → ℝ} {x y z : ℝ}
    (h : HasDerivAt F y (u x)) (k : HasDerivAt u z x) (C : ℝ) :
    HasDerivAt (fun t => F (u t) + C) (y*z) x := (law7 h k).add_const C

theorem exercise255 (g h : ℝ → ℝ) (x : ℝ)
    (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x) :
    deriv (g ∘ h) x = deriv g (h x) * deriv h x :=
  (hg.hasDerivAt.comp x hh.hasDerivAt).deriv

theorem example30 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((3 * (t ^ 2)) + 4) ^ 5) / 5))
      (6*x*(3*x^2+4)^4) x := by
  convert (((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (4 : ℝ))).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint25 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 3) - 3) ^ 3) / 3))
      (3*x^2*(x^3-3)^2) x := by
  convert (((((hasDerivAt_id' x).pow 3).sub (hasDerivAt_const x (3 : ℝ))).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example31 (x : ℝ) (hp : 0 < ((x ^ 2) - 5)) :
    HasDerivAt (fun t : ℝ => (((sqrt ((t ^ 2) - 5)) ^ 3) / 3))
      (x*√(x^2-5)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((((hasDerivAt_id' x).pow 2).sub (hasDerivAt_const x (5 : ℝ))).sqrt hp.ne').pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint26 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 3) + 5) ^ 10) / 30))
      (x^2*(x^3+5)^9) x := by
  convert (((((hasDerivAt_id' x).pow 3).add (hasDerivAt_const x (5 : ℝ))).pow 10).div (hasDerivAt_const x (30 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example32 (x : ℝ) (hn : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (2 * ((cos t) ^ 2))))
      (sin x/cos x^3) x := by
  have h1 : (2 * ((cos x) ^ 2)) ≠ 0 := by positivity
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).cos).pow 2)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint27 (x : ℝ) (h1 : (sin x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (sin t)))
      (cos x/sin x^2) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_id' x).sin) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example33 (x : ℝ) (hp : 0 < (x - 1)) :
    HasDerivAt (fun t : ℝ => (((2 * (sqrt (t - 1))) * (t + 2)) / 3))
      (x/√(x-1)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).sqrt hp.ne')).mul ((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ)))).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> nlinarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*x^2) he,congrArg (fun z : ℝ => z*x^3) he,congrArg (fun z : ℝ => z^2) he,congrArg (fun z : ℝ => z*√((x - 1))) he])

theorem checkpoint28 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((cos t) ^ 4)) / 4))
      (cos x^3*sin x) x := by
  convert (((((hasDerivAt_id' x).cos).pow 4).neg).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example34Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((1 + (2 * (t ^ 3))) ^ 6) / 36))
      (x^2*(1+2*x^3)^5) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3))).pow 6).div (hasDerivAt_const x (36 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint29Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((2 * (t ^ 2)) - 3) ^ 6) / 24))
      (x*(2*x^2-3)^5) x := by
  convert (((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).sub (hasDerivAt_const x (3 : ℝ))).pow 6).div (hasDerivAt_const x (24 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example35Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((exp ((4 * (t ^ 2)) + 3)) / 8))
      (x*exp (4*x^2+3)) x := by
  convert (((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (3 : ℝ))).exp).div (hasDerivAt_const x (8 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem checkpoint30Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2 * (sin ((π / 2) * (t ^ 3)))) / (3 * π)))
      (x^2*cos (π/2*x^3)) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).mul ((((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by positivity)).mul ((hasDerivAt_id' x).pow 3)).sin)).div ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_const x (π : ℝ))) (show (3:ℝ)*π ≠ 0 by positivity)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise256 (x : ℝ) (hp : 0 < (x + 1)) :
    HasDerivAt (fun t : ℝ => (((2 * ((sqrt (t + 1)) ^ 3)) * ((3 * t) - 2)) / 15))
      (x*√(x+1)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (2 : ℝ)).mul ((((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))).sqrt hp.ne').pow 3)).mul (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (2 : ℝ)))).div (hasDerivAt_const x (15 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> nlinarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*x^2) he,congrArg (fun z : ℝ => z*x^3) he,congrArg (fun z : ℝ => z^2) he,congrArg (fun z : ℝ => z*√((x + 1))) he])

theorem exercise257 (x : ℝ) (hp : 0 < (x - 1)) :
    HasDerivAt (fun t : ℝ => (((2 * (sqrt (t - 1))) * (((3 * (t ^ 2)) + (4 * t)) + 8)) / 15))
      (x^2/√(x-1)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).sqrt hp.ne')).mul ((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))).add (hasDerivAt_const x (8 : ℝ)))).div (hasDerivAt_const x (15 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> nlinarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*x^2) he,congrArg (fun z : ℝ => z*x^3) he,congrArg (fun z : ℝ => z^2) he,congrArg (fun z : ℝ => z*√((x - 1))) he])

theorem exercise258 (x : ℝ) (hp : 0 < ((4 * (x ^ 2)) + 9)) :
    HasDerivAt (fun t : ℝ => (((sqrt ((4 * (t ^ 2)) + 9)) ^ 3) / 12))
      (x*√(4*x^2+9)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (9 : ℝ))).sqrt hp.ne').pow 3).div (hasDerivAt_const x (12 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise259 (x : ℝ) (hp : 0 < ((4 * (x ^ 2)) + 9)) :
    HasDerivAt (fun t : ℝ => ((sqrt ((4 * (t ^ 2)) + 9)) / 4))
      (x/√(4*x^2+9)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (9 : ℝ))).sqrt hp.ne').div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise260 (x : ℝ) (h1 : (8 * ((4 * (x ^ 2)) + 9)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (8 * ((4 * (t ^ 2)) + 9))))
      (x/(4*x^2+9)^2) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (8 : ℝ)).mul (((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (9 : ℝ)))) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise261 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t + 1) ^ 5) / 5))
      ((x+1)^4) x := by
  convert ((((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise262 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t - 1) ^ 6) / 6))
      ((x-1)^5) x := by
  convert ((((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).pow 6).div (hasDerivAt_const x (6 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise263 (x : ℝ) (hn : 2*x-3 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (12 * (((2 * t) - 3) ^ 6))))
      (1/(2*x-3)^7) x := by
  have h1 : (12 * (((2 * x) - 3) ^ 6)) ≠ 0 := by positivity
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (12 : ℝ)).mul ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (3 : ℝ))).pow 6)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise264 (x : ℝ) (hn : 3*x-2 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (30 * (((3 * t) - 2) ^ 10))))
      (1/(3*x-2)^11) x := by
  have h1 : (30 * (((3 * x) - 2) ^ 10)) ≠ 0 := by positivity
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (30 : ℝ)).mul ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (2 : ℝ))).pow 10)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise265 (x : ℝ) (hp : 0 < ((x ^ 2) + 1)) :
    HasDerivAt (fun t : ℝ => (sqrt ((t ^ 2) + 1)))
      (x/√(x^2+1)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).sqrt hp.ne') using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise266 (x : ℝ) (hp : 0 < (1 - (x ^ 2))) :
    HasDerivAt (fun t : ℝ => (-(sqrt (1 - (t ^ 2)))))
      (x/√(1-x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne').neg) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise267 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 2) - (2 * t)) ^ 4) / 8))
      ((x-1)*(x^2-2*x)^3) x := by
  convert (((((hasDerivAt_id' x).pow 2).sub ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).pow 4).div (hasDerivAt_const x (8 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise268 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 3) - (3 * (t ^ 2))) ^ 3) / 9))
      ((x^2-2*x)*(x^3-3*x^2)^2) x := by
  convert (((((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).pow 3).div (hasDerivAt_const x (9 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise269 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin t) - (((sin t) ^ 3) / 3)))
      (cos x^3) x := by
  convert (((hasDerivAt_id' x).sin).sub ((((hasDerivAt_id' x).sin).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> nlinarith only [congrArg (fun z : ℝ => z*cos x) (sin_sq_add_cos_sq x)])

theorem exercise270 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((cos t) ^ 3) / 3) - (cos t)))
      (sin x^3) x := by
  convert (((((hasDerivAt_id' x).cos).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> nlinarith only [congrArg (fun z : ℝ => z*sin x) (sin_sq_add_cos_sq x)])

theorem exercise272 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((1 - (t ^ 2)) ^ 11)) / 22))
      (x*(1-x^2)^10) x := by
  convert (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).pow 11).neg).div (hasDerivAt_const x (22 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise273 (x : ℝ) (hn : 11*x-7 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (22 * (((11 * t) - 7) ^ 2))))
      (1/(11*x-7)^3) x := by
  have h1 : (22 * (((11 * x) - 7) ^ 2)) ≠ 0 := by positivity
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (22 : ℝ)).mul ((((hasDerivAt_const x (11 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (7 : ℝ))).pow 2)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise274 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((7 * t) - 11) ^ 5) / 35))
      ((7*x-11)^4) x := by
  convert (((((hasDerivAt_const x (7 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (11 : ℝ))).pow 5).div (hasDerivAt_const x (35 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise275 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((cos t) ^ 4)) / 4))
      (cos x^3*sin x) x := by
  convert (((((hasDerivAt_id' x).cos).pow 4).neg).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise276 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin t) ^ 4) / 4))
      (sin x^3*cos x) x := by
  convert ((((hasDerivAt_id' x).sin).pow 4).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise277 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((cos (π * t)) ^ 3)) / (3 * π)))
      (cos (π*x)^2*sin (π*x)) x := by
  convert ((((((hasDerivAt_const x (π : ℝ)).mul (hasDerivAt_id' x)).cos).pow 3).neg).div ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_const x (π : ℝ))) (show (3:ℝ)*π ≠ 0 by positivity)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise278 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((sin t) ^ 3) / 3) - (((sin t) ^ 5) / 5)))
      (sin x^2*cos x^3) x := by
  convert (((((hasDerivAt_id' x).sin).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub ((((hasDerivAt_id' x).sin).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> nlinarith only [congrArg (fun z : ℝ => z*sin x^2*cos x) (sin_sq_add_cos_sq x)])

theorem exercise279 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin (t ^ 2)) ^ 2) / 4))
      (x*sin (x^2)*cos (x^2)) x := by
  convert (((((hasDerivAt_id' x).pow 2).sin).pow 2).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise280 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((cos (t ^ 3)) ^ 3)) / 9))
      (x^2*cos (x^3)^2*sin (x^3)) x := by
  convert ((((((hasDerivAt_id' x).pow 3).cos).pow 3).neg).div (hasDerivAt_const x (9 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise281 (x : ℝ) (hn : x^3-3 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (3 * ((t ^ 3) - 3))))
      (x^2/(x^3-3)^2) x := by
  have h1 : (3 * ((x ^ 3) - 3)) ≠ 0 := by positivity
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (3 : ℝ)).mul (((hasDerivAt_id' x).pow 3).sub (hasDerivAt_const x (3 : ℝ)))) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise282 (x : ℝ) (hp : 0 < (1 - (x ^ 2))) :
    HasDerivAt (fun t : ℝ => ((((sqrt (1 - (t ^ 2))) ^ 3) / 3) - (sqrt (1 - (t ^ 2)))))
      (x^3/√(1-x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne').pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne')) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring_nf <;> nlinarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*x^2) he,congrArg (fun z : ℝ => z*x^3) he,congrArg (fun z : ℝ => z^2) he,congrArg (fun z : ℝ => z*√((1 - (x ^ 2)))) he])

theorem exercise283 (x : ℝ) (hp : 0 < (1 - (x ^ 3))) (h2 : (3 * (sqrt (1 - (x ^ 3)))) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((2 / (3 * (sqrt (1 - (t ^ 3))))) + ((2 * (sqrt (1 - (t ^ 3)))) / 3)))
      (x^5/√(1-x^3)^3) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((hasDerivAt_const x (2 : ℝ)).div ((hasDerivAt_const x (3 : ℝ)).mul (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 3)).sqrt hp.ne')) h2).add (((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 3)).sqrt hp.ne')).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring_nf <;> nlinarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*x^2) he,congrArg (fun z : ℝ => z*x^3) he,congrArg (fun z : ℝ => z^2) he,congrArg (fun z : ℝ => z*√((1 - (x ^ 3)))) he])

theorem exercise285 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((1 - ((cos t) ^ 3)) ^ 11) / 33))
      ((1-cos x^3)^10*cos x^2*sin x) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).cos).pow 3)).pow 11).div (hasDerivAt_const x (33 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise286 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((((cos t) ^ 2) - (2 * (cos t))) ^ 4)) / 8))
      ((cos x-1)*(cos x^2-2*cos x)^3*sin x) x := by
  convert (((((((hasDerivAt_id' x).cos).pow 2).sub ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).cos))).pow 4).neg).div (hasDerivAt_const x (8 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise287 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((sin t) ^ 3) - (3 * ((sin t) ^ 2))) ^ 4) / 12))
      ((sin x^2-2*sin x)*(sin x^3-3*sin x^2)^3*cos x) x := by
  convert ((((((hasDerivAt_id' x).sin).pow 3).sub ((hasDerivAt_const x (3 : ℝ)).mul (((hasDerivAt_id' x).sin).pow 2))).pow 4).div (hasDerivAt_const x (12 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem example34 : (∫ x : ℝ in 0..1, x^2*(1+2*x^3)^5) = 182/9 := by
  rw [evaluate example34Primitive (by fun_prop)]
  norm_num

theorem checkpoint29 : (∫ x : ℝ in (-1)..0, x*(2*x^2-3)^5) = 91/3 := by
  rw [evaluate checkpoint29Primitive (by fun_prop)]
  norm_num

theorem example35 : (∫ x : ℝ in 0..1, x*exp (4*x^2+3)) = (exp 7-exp 3)/8 := by
  rw [evaluate example35Primitive (by fun_prop)]
  norm_num
  <;> ring

theorem checkpoint30 : (∫ x : ℝ in 0..1, x^2*cos (π/2*x^3)) = 2/(3*π) := by
  rw [evaluate checkpoint30Primitive (by fun_prop)]
  simp

theorem example36 : (∫ x : ℝ in 0..π/2, cos x^2) = π/4 := by
  rw [integral_cos_sq]
  simp
  <;> ring

/-- An affine factor left over after substitution. -/
theorem affinePower (u : ℝ → ℝ) (x v : ℝ) (h : HasDerivAt u v x) :
    HasDerivAt (fun t => u t^100/100 - u t^101/101) ((1-u x)*u x^99*v) x := by
  apply (((h.pow 100).div_const 100).sub ((h.pow 101).div_const 101)).congr_deriv
  norm_num
  <;> ring

set_option maxRecDepth 4096 in
theorem exercise271 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-t)^101/101 - (1-t)^100/100) (x*(1-x)^99) x := by
  have h := (affinePower (fun t => 1-t) x (-1) ((hasDerivAt_id' x).const_sub 1)).neg
  have hn : (fun t : ℝ => (1-t)^101/101 - (1-t)^100/100) = -(fun t : ℝ => (1-t)^100/100 - (1-t)^101/101) := by
    funext t
    rw [Pi.neg_apply,neg_sub]
  rw [hn]
  simp only [sub_sub_cancel,mul_neg_one,neg_neg] at h
  exact h

theorem exercise284 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-cos t)^100/100 - (1-cos t)^101/101)
      (cos x*(1-cos x)^99*sin x) x := by
  have h := affinePower (fun t => 1-cos t) x (- -sin x) ((Real.hasDerivAt_cos x).const_sub 1)
  simpa only [sub_sub_cancel, neg_neg] using h

theorem exercise288Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-((1 - t) ^ 3)))
      (3*(1-x)^2) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow 3).neg) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise288 : (∫ x : ℝ in 0..2, 3*(1-x)^2) = 2 := by
  rw [evaluate exercise288Primitive (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise289Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((1 - (t ^ 2)) ^ 4)) / 8))
      (x*(1-x^2)^3) x := by
  convert (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).pow 4).neg).div (hasDerivAt_const x (8 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise289 : (∫ x : ℝ in (-1)..2, x*(1-x^2)^3) = -81/8 := by
  rw [evaluate exercise289Primitive (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise290Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((1 - (cos t)) ^ 3) / 3))
      (sin x*(1-cos x)^2) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).cos)).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise290 : (∫ x : ℝ in 0..π, sin x*(1-cos x)^2) = 8/3 := by
  rw [evaluate exercise290Primitive (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise291Primitive (x : ℝ) (h1 : (2 * ((x ^ 2) + 1)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (2 * ((t ^ 2) + 1))))
      (x/(x^2+1)^2) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ)))) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise291 : (∫ x : ℝ in (-1)..1, x/(x^2+1)^2) = 0 := by
  rw [evaluate (fun x => exercise291Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise292Primitive (x : ℝ) (hp : 0 < (1 - (x ^ 2))) :
    HasDerivAt (fun t : ℝ => ((-((sqrt (1 - (t ^ 2))) ^ 3)) / 3))
      (x*√(1-x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne').pow 3).neg).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise293Primitive (x : ℝ) (hp : 0 < (1 + (x ^ 2))) :
    HasDerivAt (fun t : ℝ => (sqrt (1 + (t ^ 2))))
      (x/√(1+x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)).sqrt hp.ne') using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise293 : (∫ x : ℝ in 0..1, x/√(1+x^2)) = √2-1 := by
  rw [evaluate (fun x => exercise293Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise294Primitive (x : ℝ) (hp : 0 < (5 + (x ^ 2))) :
    HasDerivAt (fun t : ℝ => (sqrt (5 + (t ^ 2))))
      (x/√(5+x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((hasDerivAt_const x (5 : ℝ)).add ((hasDerivAt_id' x).pow 2)).sqrt hp.ne') using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise294 : (∫ x : ℝ in 0..2, x/√(5+x^2)) = 3-√5 := by
  rw [evaluate (fun x => exercise294Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  have hs : √(9:ℝ) = 3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [hs]
  <;> ring

theorem exercise295Primitive (x : ℝ) (hp : 0 < (1 + (x ^ 3))) :
    HasDerivAt (fun t : ℝ => ((2 * (sqrt (1 + (t ^ 3)))) / 3))
      (x^2/√(1+x^3)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 3)).sqrt hp.ne')).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise296Primitive (x : ℝ) (h1 : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((tan t) ^ 2) / 2))
      (1/cos x^2*tan x) x := by
  convert ((((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x)).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise297Primitive (x : ℝ) (h1 : (3 * ((cos x) ^ 3)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (3 * ((cos t) ^ 3))))
      (sin x/cos x^4) x := by
  have hn : cos x ≠ 0 := by intro e; apply h1; simp [e]
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (3 : ℝ)).mul (((hasDerivAt_id' x).cos).pow 3)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise298 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (((t ^ 2) + t) - 6)))
      ((2*x+1)*exp (x^2+x-6)) x := by
  convert (((((hasDerivAt_id' x).pow 2).add (hasDerivAt_id' x)).sub (hasDerivAt_const x (6 : ℝ))).exp) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise299 (x : ℝ) (h1 : (2 * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sin (log (2 * t))))
      (cos (log (2*x))/x) x := by
  have hn : x ≠ 0 := by intro e; apply h1; simp [e]
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).log h1).sin) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise300 (x : ℝ) (h1 : ((((x ^ 3) + (x ^ 2)) + x) + 4) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log ((((t ^ 3) + (t ^ 2)) + t) + 4)))
      ((3*x^2+2*x+1)/(x^3+x^2+x+4)) x := by
  convert ((((((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_id' x)).add (hasDerivAt_const x (4 : ℝ))).log h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise301 (x : ℝ) (h1 : (2 * ((cos x) ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (2 * ((cos t) ^ 2))))
      (sin x/cos x^3) x := by
  have hn : cos x ≠ 0 := by intro e; apply h1; simp [e]
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).cos).pow 2)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise302 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(exp (((-(t ^ 2)) - (4 * t)) + 3))) / 2))
      ((x+2)*exp (-x^2-4*x+3)) x := by
  convert ((((((((hasDerivAt_id' x).pow 2).neg).sub ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))).add (hasDerivAt_const x (3 : ℝ))).exp).neg).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise303 (x : ℝ) (hp : 0 < ((2 * (x ^ 3)) + 1)) :
    HasDerivAt (fun t : ℝ => (((sqrt ((2 * (t ^ 3)) + 1)) ^ 3) / 3))
      (3*x^2*√(2*x^3+1)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).add (hasDerivAt_const x (1 : ℝ))).sqrt hp.ne').pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise306Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-((cos (2 * t)) ^ 3)) / 6))
      (cos (2*x)^2*sin (2*x)) x := by
  convert ((((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).cos).pow 3).neg).div (hasDerivAt_const x (6 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise306 : (∫ x : ℝ in 0..π, cos (2*x)^2*sin (2*x)) = 0 := by
  rw [evaluate exercise306Primitive (by fun_prop (disch := intros; positivity))]
  rw [show 2*π = π+π by ring,Real.cos_add_pi]
  norm_num
  <;> ring

theorem exercise307Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin (t ^ 2)) ^ 2) / 4))
      (x*cos (x^2)*sin (x^2)) x := by
  convert (((((hasDerivAt_id' x).pow 2).sin).pow 2).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise307 : (∫ x : ℝ in 0..√π, x*cos (x^2)*sin (x^2)) = 0 := by
  rw [evaluate exercise307Primitive (by fun_prop (disch := intros; positivity))]
  rw [Real.sq_sqrt Real.pi_pos.le]
  norm_num
  <;> ring

theorem exercise308Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t - (t ^ 2)))
      (1-2*x) x := by
  convert ((hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise308 : (∫ x : ℝ in 0..1, 1-2*x) = 0 := by
  rw [evaluate exercise308Primitive (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise309Primitive (x : ℝ) (h2 : (1 + ((x - (1 / 2)) ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (-(log (1 + ((t - (1 / 2)) ^ 2)))))
      ((1-2*x)/(1+(x-1/2)^2)) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id' x).sub ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).pow 2)).log h2).neg) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise309 : (∫ x : ℝ in 0..1, (1-2*x)/(1+(x-1/2)^2)) = 0 := by
  rw [evaluate (fun x => exercise309Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise312Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin t) ^ 3) / 3))
      (sin x^2*cos x) x := by
  convert ((((hasDerivAt_id' x).sin).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise312 : (∫ x : ℝ in π/4..3*π/4, sin x^2*cos x) = 0 := by
  rw [evaluate exercise312Primitive (by fun_prop (disch := intros; positivity))]
  rw [show 3*π/4 = π-π/4 by ring,Real.sin_pi_sub]
  norm_num
  <;> ring

theorem exercise292 : (∫ x : ℝ in 0..1, x*√(1-x^2)) = 1/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ => -(√(1-t^2))^3/3) (by norm_num) (by fun_prop)
    (fun x hx => exercise292Primitive x (by nlinarith [hx.1,hx.2]))
    ((show Continuous (fun x : ℝ => x*√(1-x^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num

theorem onSegment {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt F (f x) x)
    (c : ∀ x ∈ Icc a b, ContinuousAt f x) :
    (∫ x in a..b, f x) = F b - F a := by
  have hc : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (c x hx).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => h x (by rwa [uIcc_of_le hab] at hx)) (hc.intervalIntegrable)

theorem exercise295 : (∫ x : ℝ in 0..1, x^2/√(1+x^3)) = 2*(√2-1)/3 := by
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1+x^3 := by
    have := hx.1
    positivity
  have c : ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt (fun t : ℝ => t^2/√(1+t^3)) x :=
    fun x hx => (show ContinuousAt (fun t : ℝ => t^2) x by fun_prop).div (show ContinuousAt (fun t : ℝ => √(1+t^3)) x by fun_prop) (Real.sqrt_pos.mpr (hp x hx)).ne'
  rw [onSegment zero_le_one (fun x hx => exercise295Primitive x (hp x hx)) c]
  norm_num
  <;> ring

theorem cosPositive (x : ℝ) (hx : x ∈ Icc 0 (π/4)) : 0 < cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩

theorem exercise296 : (∫ x : ℝ in 0..π/4, 1/cos x^2*tan x) = 1/2 := by
  have c : ∀ x ∈ Icc 0 (π/4), ContinuousAt (fun t : ℝ => 1/cos t^2*tan t) x := by
    intro x hx
    have hp := (cosPositive x hx).ne'
    exact (continuousAt_const.div (Real.continuous_cos.continuousAt.pow 2)
      (pow_ne_zero 2 hp)).mul (Real.continuousAt_tan.mpr hp)
  rw [onSegment (by positivity) (fun x hx => exercise296Primitive x (cosPositive x hx).ne') c]
  simp [Real.tan_pi_div_four]

theorem exercise297 : (∫ x : ℝ in 0..π/4, sin x/cos x^4) = (2*√2-1)/3 := by
  have c : ∀ x ∈ Icc 0 (π/4), ContinuousAt (fun t : ℝ => sin t/cos t^4) x :=
    fun x hx => Real.continuous_sin.continuousAt.div (Real.continuous_cos.continuousAt.pow 4)
      (pow_ne_zero 4 (cosPositive x hx).ne')
  rw [onSegment (by positivity) (fun x hx => exercise297Primitive x
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 (cosPositive x hx).ne'))) c]
  rw [Real.cos_pi_div_four,Real.cos_zero]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  <;> nlinarith [congrArg (fun z : ℝ => z^2) hs]

theorem exercise298Constant : exp ((-3:ℝ)^2+(-3)-6) + (-1) = 0 := by norm_num

theorem exercise299Oscillation (n : ℕ) :
    sin (log (2*(exp (π/2-2*n*π)/2))) = 1 ∧
    sin (log (2*(exp (-(π/2)-2*n*π)/2))) = -1 := by
  have h (x : ℝ) : sin (log (2*(exp (x-2*n*π)/2))) = sin x := by
    rw [show 2*(exp (x-2*n*π)/2) = exp (x-2*n*π) by ring,Real.log_exp,
        show x-2*n*π = x-n*(2*π) by ring,Real.sin_sub_nat_mul_two_pi]
  rw [h,h,Real.sin_neg,Real.sin_pi_div_two]
  exact ⟨rfl,rfl⟩

theorem exercise300Constant : log ((-1:ℝ)^3+(-1)^2+(-1)+4) - log 3 = 0 := by norm_num
theorem exercise301Constant : 1/(2*cos (-(π/3))^2) - 2 = 0 := by
  rw [Real.cos_neg,Real.cos_pi_div_three]
  norm_num
theorem exercise302Constant : -exp (-((-5:ℝ)^2)-4*(-5)+3)/2 + exp (-2)/2 = 0 := by
  norm_num
  <;> ring
theorem exercise303Constant : (√(2*(0:ℝ)^3+1))^3/3 - 1/3 = 0 := by norm_num

/-- With h(x) as printed, equal endpoints do not force the integral to vanish. -/
theorem exercise304 (c : ℝ) :
    let h : ℝ → ℝ := fun _ => c
    h 0 = h 1 ∧ (∫ x : ℝ in 0..1, deriv (fun t : ℝ => t) (h x) * h x) = c := by
  dsimp
  simp [intervalIntegral.integral_const]

theorem exercise304Chain {a b : ℝ} {h v g : ℝ → ℝ} (he : h a = h b)
    (d : ∀ x ∈ uIcc a b, HasDerivAt h (v x) x)
    (c : ContinuousOn v (uIcc a b)) (k : ContinuousOn (deriv g) (h '' uIcc a b)) :
    (∫ x in a..b, deriv g (h x)*v x) = 0 := by
  rw [law8 d c k,he,intervalIntegral.integral_same]

theorem exercise305 : ∃ t ∈ Ioo (0:ℝ) 2, 1-t^2 = 0 ∧ t ≠ 0 :=
  ⟨1,by constructor <;> norm_num,by norm_num,one_ne_zero⟩

theorem reflection (b : ℝ) (f : ℝ → ℝ) (h : ∀ x, f (b-x) = -f x) :
    (∫ x in (0:ℝ)..b, f x) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) f b
  simp only [sub_self,sub_zero,h,intervalIntegral.integral_neg] at e
  linarith

theorem exercise310 : (∫ t : ℝ in 0..π, sin ((t-π/2)^3)*cos (t-π/2)) = 0 := by
  apply reflection
  intro t
  rw [show π-t-π/2 = -(t-π/2) by ring,show (-(t-π/2))^3 = -((t-π/2)^3) by ring,
      Real.sin_neg,Real.cos_neg]
  ring

theorem exercise311 : (∫ t : ℝ in 0..2, (1-t)*cos (π*t)) = 0 := by
  apply reflection
  intro t
  rw [show π*(2-t) = -(π*t)+2*π by ring,Real.cos_add_two_pi,Real.cos_neg]
  ring

theorem exercise313 (f : ℝ → ℝ) (a b c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in a/c..b/c, f (c*t))/(b/c-a/c) = (∫ t in a..b, f t)/(b-a) := by
  rw [intervalIntegral.integral_comp_mul_left f hc.ne',smul_eq_mul,
    show c*(a/c) = a by field_simp,show c*(b/c) = b by field_simp,← sub_div]
  rw [div_div_eq_mul_div,mul_comm (c⁻¹),mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

/-- Both improper-integral families use this differentiated primitive. -/
theorem powerPrimitive (a s x : ℝ) (ha : a ≠ 1) (hs : s ≠ 0) (hx : 0 < 1+s*x^2) :
    HasDerivAt (fun t : ℝ => (1+s*t^2)^(1-a)/(2*s*(1-a))) (x/(1+s*x^2)^a) x := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h : HasDerivAt (fun t : ℝ => 1+s*t^2) (s*(2*x)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul s).const_add 1) using 1 <;> first | rfl | (norm_num <;> ring)
  apply ((h.rpow_const (p := 1-a) (Or.inl hx.ne')).div_const (2*s*(1-a))).congr_deriv
  simp only [show 1-a-1 = -a by ring,Real.rpow_neg hx.le]
  have hp := Real.rpow_pos_of_pos hx a
  field_simp
  <;> ring

theorem powerArea (a s x : ℝ) (ha : a ≠ 1) (hs : s ≠ 0) (hx : 0 ≤ x)
    (hp : ∀ t ∈ Icc 0 x, 0 < 1+s*t^2) :
    (∫ t : ℝ in 0..x, t/(1+s*t^2)^a) = ((1+s*x^2)^(1-a)-1)/(2*s*(1-a)) := by
  have hc : ∀ t ∈ Icc 0 x, ContinuousAt (fun u : ℝ => u/(1+s*u^2)^a) t := by
    intro t ht
    have hu := hp t ht
    exact continuousAt_id.div
      ((show ContinuousAt (fun u : ℝ => 1+s*u^2) t by fun_prop).rpow_const (Or.inl hu.ne'))
      (Real.rpow_pos_of_pos hu a).ne'
  rw [onSegment hx (fun t ht => powerPrimitive a s t ha hs (hp t ht)) hc]
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,Real.one_rpow,← sub_div]


theorem exercise314 (a x : ℝ) (ha : 0 < a) (hn : a ≠ 1) (hx : 0 ≤ x) :
    (∫ t : ℝ in 0..x, t/(1+t^2)^a) = ((1+x^2)^(1-a)-1)/(2*(1-a)) := by
  simpa only [one_mul,mul_one] using powerArea a 1 x hn one_ne_zero hx (by intros; positivity)

theorem exercise315 (a x : ℝ) (ha : 0 < a) (hn : a ≠ 1) (hx : 0 ≤ x) (hk : x < 1) :
    (∫ t : ℝ in 0..x, t/(1-t^2)^a) = (1-(1-x^2)^(1-a))/(2*(1-a)) := by
  have h := powerArea a (-1) x hn (by norm_num) hx
    (by intro t ht; nlinarith [ht.1,ht.2])
  simp only [neg_one_mul,← sub_eq_add_neg] at h
  rw [h,show 2*(-1:ℝ)*(1-a) = -(2*(1-a)) by ring,div_neg,← neg_div,neg_sub]


theorem exercise315Log (x : ℝ) (hx : 0 ≤ x) (hk : x < 1) :
    (∫ t : ℝ in 0..x, t/(1-t^2)) = -log (1-x^2)/2 := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hd : ∀ t ∈ Icc 0 x, HasDerivAt (fun u : ℝ => -log (1-u^2)/2) (t/(1-t^2)) t := by
    intro t ht
    have h := hp t ht
    apply ((((hasDerivAt_pow 2 t).const_sub 1).log h.ne').neg.div_const 2).congr_deriv
    norm_num
    <;> field_simp <;> ring
  have hc : ∀ t ∈ Icc 0 x, ContinuousAt (fun u : ℝ => u/(1-u^2)) t :=
    fun t ht => continuousAt_id.div (show ContinuousAt (fun x : ℝ => 1-x^2) t by fun_prop) (hp t ht).ne'
  rw [onSegment hx hd hc]
  simp

theorem exercise314Converges (a : ℝ) (ha : 1 < a) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1+t^2)^a) atTop (𝓝 (1/(2*(a-1)))) := by
  have u : Tendsto (fun x : ℝ => 1+x^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with x hx
    nlinarith [sq_nonneg (x-1)]
  have v := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp u
  have h : Tendsto (fun x : ℝ => ((1+x^2)^(1-a)-1)/(2*(1-a))) atTop (𝓝 (1/(2*(a-1)))) := by
    rw [show 1/(2*(a-1)) = (0-1)/(2*(1-a)) by
      have hn : 1-a ≠ 0 := by linarith
      field_simp <;> ring]
    simpa only [Function.comp_def,neg_sub] using (v.sub_const 1).div_const (2*(1-a))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact (exercise314 a x (by linarith) ha.ne' hx).symm

theorem exercise315Converges (a : ℝ) (ha : 0 < a) (hk : a < 1) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1-t^2)^a) (𝓝[<] 1) (𝓝 (1/(2*(1-a)))) := by
  have c : Continuous (fun x : ℝ => (1-(1-x^2)^(1-a))/(2*(1-a))) := by
    have : 0 ≤ 1-a := by linarith
    fun_prop (disch := assumption)
  have h := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simp only [one_pow,sub_self, Real.zero_rpow (sub_ne_zero.mpr hk.ne'),sub_zero] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin] with x hx hy
  exact (exercise315 a x ha hk.ne (le_of_lt (show 0 < x from hx)) hy).symm

theorem exercise317 (a b : ℝ) (ha : 0 < a) :
    (∫ x : ℝ in (-a)..a, b*√(1-x^2/a^2)) = ∫ t : ℝ in 0..π, a*b*sin t^2 := by
  have h := law8 (a := 0) (b := π) (u := fun t => a*cos t) (v := fun t => a*(-sin t))
    (f := fun x => b*√(1-x^2/a^2)) (fun t _ => (Real.hasDerivAt_cos t).const_mul a)
    (by fun_prop) (by fun_prop)
  rw [Real.cos_zero,Real.cos_pi,mul_one,mul_neg_one,intervalIntegral.integral_symm (-a) a] at h
  rw [show (∫ x in (-a)..a, b*√(1-x^2/a^2)) = -(∫ t in (0:ℝ)..π, b*√(1-(a*cos t)^2/a^2)*(a*(-sin t))) by rw [h, neg_neg],← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have he : 1-(a*cos t)^2/a^2 = sin t^2 := by
    rw [mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
    linarith [Real.sin_sq_add_cos_sq t]
  dsimp
  rw [he, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ht)]
  ring

theorem exercise316 : (∫ x : ℝ in (-1)..1, √(1-x^2)) = ∫ t : ℝ in 0..π, sin t^2 := by
  simpa using exercise317 1 1 one_pos

theorem exercise318Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((-2) * (cos (3 * t))) / 3) - ((cos (2 * t)) / 2)))
      (2*sin (3*x)+sin (2*x)) x := by
  convert (((((hasDerivAt_const x (2 : ℝ)).neg).mul (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).cos)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).cos).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise319Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((2 * (sin (3 * t))) / 3) - ((sin (2 * t)) / 2)))
      (2*cos (3*x)-cos (2*x)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sin)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).sin).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise318 : (∫ t : ℝ in 0..π, 2*sin (3*t)+sin (2*t)) = 4/3 := by
  rw [evaluate exercise318Primitive (by fun_prop),show 3*π = π+2*π by ring,Real.cos_add_two_pi]
  norm_num

theorem exercise319 : (∫ t : ℝ in 0..π, 2*cos (3*t)-cos (2*t)) = 0 := by
  rw [evaluate exercise319Primitive (by fun_prop),show 3*π = π+2*π by ring,Real.sin_add_two_pi]
  norm_num

theorem exercise289Area :
    -(∫ x : ℝ in (-1)..0, x*(1-x^2)^3) + (∫ x : ℝ in 0..1, x*(1-x^2)^3) -
      (∫ x : ℝ in 1..2, x*(1-x^2)^3) = 83/8 := by
  rw [evaluate exercise289Primitive (by fun_prop),evaluate exercise289Primitive (by fun_prop),
    evaluate exercise289Primitive (by fun_prop)]
  norm_num

theorem exercise289Signs (x : ℝ) :
    (x ∈ Icc (-1:ℝ) 0 → x*(1-x^2)^3 ≤ 0) ∧
    (x ∈ Icc (0:ℝ) 1 → 0 ≤ x*(1-x^2)^3) ∧
    (x ∈ Icc (1:ℝ) 2 → x*(1-x^2)^3 ≤ 0) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h.2 (pow_nonneg (by nlinarith [h.1,h.2]) _)
  · intro h
    exact mul_nonneg h.1 (pow_nonneg (by nlinarith [h.1,h.2]) _)
  · intro h
    rw [show (1-x^2)^3 = -((x^2-1)^3) by ring,mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [h.1]) (pow_nonneg (by nlinarith [h.1]) _))

theorem exercise291Area :
    -(∫ x : ℝ in (-1)..0, x/(x^2+1)^2) + (∫ x : ℝ in 0..1, x/(x^2+1)^2) = 1/2 := by
  rw [evaluate (fun x => exercise291Primitive x (by positivity)) (by fun_prop (disch := intros; positivity)),
    evaluate (fun x => exercise291Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  norm_num

theorem exercise291Signs (x : ℝ) : 0 ≤ x/(x^2+1)^2 ↔ 0 ≤ x := by
  rw [le_div_iff₀ (by positivity),zero_mul]

theorem exercise314Diverges (a : ℝ) (ha : 0 < a) (hk : a < 1) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1+t^2)^a) atTop atTop := by
  have u : Tendsto (fun x : ℝ => 1+x^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with x hx
    nlinarith [sq_nonneg (x-1)]
  have v := (tendsto_rpow_atTop (sub_pos.mpr hk)).comp u
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (0:ℝ),v.eventually (eventually_ge_atTop (b*(2*(1-a))+1))] with x hx hv
  change b*(2*(1-a))+1 ≤ (1+x^2)^(1-a) at hv
  rw [exercise314 a x ha hk.ne hx, le_div_iff₀ (by linarith)]
  linarith

theorem approachPole : Tendsto (fun x : ℝ => 1-x^2) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have c : Continuous (fun x : ℝ => 1-x^2) := by fun_prop
    simpa using (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with x (hx : 0 < x) (hy : x < 1)
    change 0 < 1-x^2
    nlinarith

theorem exercise315Diverges (a : ℝ) (ha : 1 < a) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1-t^2)^a) (𝓝[<] 1) atTop := by
  have v := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ha)).comp approachPole
  apply tendsto_atTop.2
  intro b
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin,v.eventually (eventually_ge_atTop (1-b*(2*(1-a))))] with x
      (hx : 0 < x) (hy : x < 1) hv
  change 1-b*(2*(1-a)) ≤ (1-x^2)^(1-a) at hv
  rw [exercise315 a x (by linarith) ha.ne' hx.le hy, le_div_iff_of_neg (by linarith)]
  linarith

theorem exercise315LogDiverges :
    Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1-t^2)) (𝓝[<] 1) atTop := by
  have v := Real.tendsto_log_nhdsGT_zero.comp approachPole
  apply tendsto_atTop.2
  intro b
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin,v.eventually (eventually_le_atBot (-2*b))] with x
      (hx : 0 < x) (hy : x < 1) hv
  change log (1-x^2) ≤ -2*b at hv
  rw [exercise315Log x hx.le hy]
  linarith

theorem exercise256Substitution (x : ℝ) :
    x*√(x+1) = ((x+1)-1)*√(x+1) := by ring

theorem exercise257Substitution (x : ℝ) :
    x^2/√(x-1) = ((x-1)+1)^2/√(x-1) := by ring

theorem exercise258Substitution (x : ℝ) :
    x*√(4*x^2+9) = (√(4*x^2+9)/8)*(8*x) := by ring

theorem exercise259Substitution (x : ℝ) :
    x/√(4*x^2+9) = (1/(8*√(4*x^2+9)))*(8*x) := by ring

theorem exercise260Substitution (x : ℝ) :
    x/(4*x^2+9)^2 = (1/(8*(4*x^2+9)^2))*(8*x) := by field_simp <;> ring

theorem logarithmicSequence (p : ℝ) :
    Tendsto (fun n : ℕ => exp (p-2*n*π)/2) atTop (𝓝[>] 0) := by
  have he : Tendsto (fun n : ℕ => p-2*n*π) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((p-b)/(2*π)))] with n hn
    have hu := (div_le_iff₀ (by positivity : 0 < 2*π)).mp hn
    nlinarith
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Function.comp_def,zero_div] using (Real.tendsto_exp_atBot.comp he).div_const 2
  · exact Eventually.of_forall (fun n => show 0 < exp (p-2*n*π)/2 by positivity)

theorem exercise299NoLimit (L : ℝ) :
    ¬ Tendsto (fun x : ℝ => sin (log (2*x))) (𝓝[>] 0) (𝓝 L) := by
  intro h
  have a : L = 1 := tendsto_nhds_unique (h.comp (logarithmicSequence (π/2)))
    (tendsto_const_nhds.congr (fun n => (exercise299Oscillation n).1.symm))
  have b : L = -1 := tendsto_nhds_unique (h.comp (logarithmicSequence (-(π/2))))
    (tendsto_const_nhds.congr (fun n => (exercise299Oscillation n).2.symm))
  linarith

theorem exercise305Divergence (L : ℝ) :
    ¬ Tendsto (fun x : ℝ => ∫ t : ℝ in 0..x, t/(1-t^2)) (𝓝[<] 1) (𝓝 L) :=
  exercise315LogDiverges.not_tendsto (disjoint_nhds_atTop L).symm

end PhysicsDegree.Integration.Substitution
end
