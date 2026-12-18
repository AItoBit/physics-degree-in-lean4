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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Applications.Antiderivatives

open Real

/-- Primitives on an open interval differ by a single additive constant. -/
theorem law14 (s : Set ℝ) (ho : IsOpen s) (hc : IsPreconnected s)
    (F G f : ℝ → ℝ) (a : ∀ x ∈ s, HasDerivAt F (f x) x)
    (b : ∀ x ∈ s, HasDerivAt G (f x) x) :
    ∃ c : ℝ, ∀ x ∈ s, F x = G x + c := by
  obtain ⟨c,h⟩ := ho.exists_eq_add_of_deriv_eq hc
    (show DifferentiableOn ℝ F s from fun x hx => (a x hx).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ G s from fun x hx => (b x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (a x hx).deriv.trans (b x hx).deriv.symm)
  exact ⟨c,fun x hx => h hx⟩

theorem law14Add {F : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt F d a) (c : ℝ) :
    HasDerivAt (fun t => F t+c) d a := h.add_const c

theorem law15 (x n : ℝ) (hx : 0 < x) (hn : n ≠ -1) :
    HasDerivAt (fun t : ℝ => t^(n+1)/(n+1)) (x^n) x := by
  have p : n+1 ≠ 0 := by intro e; apply hn; linarith
  have h := ((hasDerivAt_id' x).rpow_const (p := n+1) (Or.inl hx.ne')).div_const (n+1)
  convert h using 1 <;> first | rfl | (simp only [one_mul,add_sub_cancel_right]; field_simp)

theorem law16 {F G : ℝ → ℝ} {x a b : ℝ} (u : HasDerivAt F a x)
    (v : HasDerivAt G b x) (k : ℝ) :
    HasDerivAt (fun t => F t+G t) (a+b) x ∧ HasDerivAt (fun t => F t-G t) (a-b) x ∧
    HasDerivAt (fun t => k*F t) (k*a) x := ⟨u.add v,u.sub v,u.const_mul k⟩

theorem example50A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t ^ 3))
      (3*x^2) x := by
  convert ((hasDerivAt_id' x).pow 3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example50B (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (log t))
      (1/x) x := by
  convert ((hasDerivAt_id' x).log h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example50C (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin t))
      (cos x) x := by
  convert ((hasDerivAt_id' x).sin) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example50D (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp t))
      (exp x) x := by
  convert ((hasDerivAt_id' x).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint49 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(cos t)))
      (sin x) x := by
  convert (((hasDerivAt_id' x).cos).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example51A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) + (exp t)))
      (x+exp x) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).add ((hasDerivAt_id' x).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example51B (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t * (exp t)) - (exp t)))
      (x*exp x) x := by
  convert (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).exp)).sub ((hasDerivAt_id' x).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint50 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t * (sin t)) + (cos t)))
      (x*cos x) x := by
  convert (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sin)).add ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example52A (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((5 * (t ^ 4)) / 4) - ((7 * (t ^ 3)) / 3)) + ((3 * (t ^ 2)) / 2)) + (4 * t)))
      (5*x^3-7*x^2+3*x+4) x := by
  convert ((((((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (7 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).add (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).add ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example52C (x : ℝ) :
    HasDerivAt (fun t : ℝ => (4 * (arctan t)))
      (4/(1+x^2)) x := by
  convert ((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).arctan)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example52D (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (-(cos t)))
      (tan x*cos x) x := by
  convert (((hasDerivAt_id' x).cos).neg) using 1 <;>
    first | rfl | (rw [Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ hc]; ring)

theorem checkpoint51 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 4) - ((5 * (t ^ 3)) / 3)) + ((t ^ 2) / 2)) - (7 * t)))
      (4*x^3-5*x^2+x-7) x := by
  convert (((((hasDerivAt_id' x).pow 4).sub (((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).add (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).sub ((hasDerivAt_const x (7 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example53 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(cos t)) + 6))
      (sin x) x := by
  convert ((((hasDerivAt_id' x).cos).neg).add (hasDerivAt_const x (6 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint52 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((-3) / t) + 5))
      (3/x^2) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).neg).div (hasDerivAt_id' x) h1).add (hasDerivAt_const x (5 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise465 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((5 * (t ^ 3)) + (2 * (t ^ 2))) + (3 * t)) + 1))
      (15*x^2+4*x+3) x := by
  convert (((((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x))).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise466 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) + (4 * t)) + 1))
      (2*x+4) x := by
  convert ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise467 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) * (exp t)))
      (exp x*(x^2+2*x)) x := by
  convert (((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise468 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (cos t))
      (-sin x) x := by
  convert ((hasDerivAt_id' x).cos) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise469 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp t))
      (exp x) x := by
  convert ((hasDerivAt_id' x).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise470 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((-1) / t) + ((t ^ 2) / 2)))
      (1/x^2+x) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).neg).div (hasDerivAt_id' x) h1).add (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise471 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((exp t) - (t ^ 3)) - (cos t)))
      (exp x-3*x^2+sin x) x := by
  convert ((((hasDerivAt_id' x).exp).sub ((hasDerivAt_id' x).pow 3)).sub ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise472 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((exp t) + ((3 * (t ^ 2)) / 2)) - ((t ^ 3) / 3)))
      (exp x+3*x-x^2) x := by
  convert ((((hasDerivAt_id' x).exp).add (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise473 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 2) / 2) - t) - ((cos (2 * t)) / 2)))
      (x-1+sin (2*x)) x := by
  convert (((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (hasDerivAt_id' x)).sub ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).cos).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise474 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 5) + ((2 * (t ^ 6)) / 3)))
      (5*x^4+4*x^5) x := by
  convert (((hasDerivAt_id' x).pow 5).add (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 6)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise475 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) + (4 * (t ^ 3))))
      (x+12*x^2) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).add ((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 3))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise480 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-2) * (cos t)) - ((cos (2 * t)) / 2)))
      (2*sin x+sin (2*x)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).neg).mul ((hasDerivAt_id' x).cos)).sub ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).cos).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise481 (x : ℝ) (h1 : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((tan t) + t))
      (1/cos x^2+1) x := by
  convert (((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x)).add (hasDerivAt_id' x)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise482 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin t) ^ 2) / 2))
      (sin x*cos x) x := by
  convert ((((hasDerivAt_id' x).sin).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise483 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((sin t) ^ 3) / 3))
      (sin x^2*cos x) x := by
  convert ((((hasDerivAt_id' x).sin).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise484 (x : ℝ) :
    HasDerivAt (fun _ : ℝ => (0:ℝ))
      (0) x := by
  convert (hasDerivAt_const x (0 : ℝ)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise486 (x : ℝ) (h1 : (sin x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((-1) / (sin t)) + ((3 * (t ^ 2)) / 2)))
      (cos x/sin x^2+3*x) x := by
  convert ((((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_id' x).sin) h1).add (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise487 (x : ℝ) (h1 : (sin x) ≠ 0) (h2 : (cos x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((-4) / (sin t)) - (1 / (cos t))))
      (4*cos x/sin x^2-sin x/cos x^2) x := by
  convert ((((hasDerivAt_const x (4 : ℝ)).neg).div ((hasDerivAt_id' x).sin) h1).sub ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).cos) h2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise488 (x : ℝ) (h1 : cos x ≠ 0) (h2 : (cos x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((8 * (tan t)) - (32 / (cos t))))
      (8/cos x^2-32*sin x/cos x^2) x := by
  convert (((hasDerivAt_const x (8 : ℝ)).mul ((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x))).sub ((hasDerivAt_const x (32 : ℝ)).div ((hasDerivAt_id' x).cos) h2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise489 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-(exp ((-4) * t))) / 8) - (cos t)))
      (1/2*exp (-4*x)+sin x) x := by
  convert (((((((hasDerivAt_const x (4 : ℝ)).neg).mul (hasDerivAt_id' x)).exp).neg).div (hasDerivAt_const x (8 : ℝ)) (by norm_num)).sub ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise490 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-t))
      (-1) x := by
  convert ((hasDerivAt_id' x).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise491 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(cos t)))
      (sin x) x := by
  convert (((hasDerivAt_id' x).cos).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise493 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((3 * t) - (2 / t)))
      (3+2/x^2) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sub ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise494 (x : ℝ) (h1 : (cos x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((1 / (cos t)) + (2 * (t ^ 2))))
      (sin x/cos x^2+4*x) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).cos) h1).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise497 (x : ℝ) (h1 : x ≠ 0) (h2 : (2 * (x ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((14 * t) - (2 / t)) - (1 / (2 * (t ^ 2)))))
      ((14*x^3+2*x+1)/x^3) x := by
  convert ((((hasDerivAt_const x (14 : ℝ)).mul (hasDerivAt_id' x)).sub ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) (by positivity))).sub ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2)) h2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise498 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((exp t) - (exp (-t))))
      (exp x+exp (-x)) x := by
  convert (((hasDerivAt_id' x).exp).sub (((hasDerivAt_id' x).neg).exp)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise499 (x : ℝ) (hx : x ≠ 0) (h2 : (2 * (x ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((3 / 2) - (1 / (2 * (t ^ 2)))))
      (1/x^3) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2)) h2)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise501 (x : ℝ) (h1 : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((sin t) + (tan t)) + 1))
      (cos x+1/cos x^2) x := by
  convert ((((hasDerivAt_id' x).sin).add ((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x))).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise502 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((t ^ 4) / 4) - ((8 * (t ^ 3)) / 3)) + (8 * (t ^ 2))) + t))
      (x^3-8*x^2+16*x+1) x := by
  convert ((((((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (8 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).add ((hasDerivAt_const x (8 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add (hasDerivAt_id' x)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise503 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((((-2) / t) - ((t ^ 3) / 6)) + (13 / 6)))
      (2/x^2-x^2/2) x := by
  convert (((((hasDerivAt_const x (2 : ℝ)).neg).div (hasDerivAt_id' x) h1).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (6 : ℝ)) (by norm_num))).add ((hasDerivAt_const x (13 : ℝ)).div (hasDerivAt_const x (6 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise515 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 3) / 3) + (2 * t)))
      (x^2+2) x := by
  convert ((((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).add ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise517 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-(cos t)) + (t ^ 2)) + 1))
      (sin x+2*x) x := by
  convert (((((hasDerivAt_id' x).cos).neg).add ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise518 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((exp t) - 1))
      (exp x) x := by
  convert (((hasDerivAt_id' x).exp).sub (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise519 (x : ℝ) (h1 : (x + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 - (1 / (t + 1))))
      (1/(x+1)^2) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))) h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise520 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((-(exp ((-2) * t))) / 2) + (t ^ 3)) + (1 / 2)))
      (exp (-2*x)+3*x^2) x := by
  convert ((((((((hasDerivAt_const x (2 : ℝ)).neg).mul (hasDerivAt_id' x)).exp).neg).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).add ((hasDerivAt_id' x).pow 3)).add ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)


def powerPrimitive (n x : ℝ) := x^(n+1)/(n+1)

theorem powerAt (n x : ℝ) (hx : 0 < x) (hn : n ≠ -1) :
    HasDerivAt (powerPrimitive n) (x^n) x := law15 x n hx hn

theorem example52B (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t^2/2 + 4*powerPrimitive (-2/3) t)
      ((x^2+4*x^((1:ℝ)/3))/x) x := by
  have a := ((hasDerivAt_id' x).pow 2).div_const 2
  have b := (powerAt (-2/3) x hx (by norm_num)).const_mul 4
  convert a.add b using 1 <;> first | rfl | skip
  rw [show (-2/3:ℝ) = 1/3-1 by norm_num,Real.rpow_sub_one hx.ne']
  push_cast
  field_simp
  <;> ring

theorem exercise476 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => 2*√t) (1/√x) x := by
  have p := Real.sqrt_pos.mpr hx
  convert (Real.hasDerivAt_sqrt hx.ne').const_mul 2 using 1 <;> first | rfl | (field_simp <;> ring)

theorem exercise477 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (powerPrimitive (3/2)) ((√x)^3) x := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx.le,show (1:ℝ)/2*↑(3:ℕ) = 3/2 by norm_num]
  exact powerAt _ _ hx (by norm_num)

theorem exercise478 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => powerPrimitive (1/3) t + powerPrimitive (1/3) (2*t)/2)
      (x^((1:ℝ)/3)+(2*x)^((1:ℝ)/3)) x := by
  have h : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have k := ((powerAt (1/3) (2*x) (by positivity) (by norm_num)).comp x h).div_const 2
  convert (powerAt (1/3) x hx (by norm_num)).add k using 1 <;> first | rfl | ring

theorem exercise479 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (powerPrimitive (-1/3)) (x^((1:ℝ)/3)/x^((2:ℝ)/3)) x := by
  rw [← Real.rpow_sub hx,show (1:ℝ)/3-2/3 = -1/3 by norm_num]
  exact powerAt _ _ hx (by norm_num)

theorem exercise485 (x : ℝ) (hs : sin x ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => -(cos t/sin t)/2-1/t) (1/2*(1/sin x)^2+1/x^2) x := by
  have d := (((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg.div_const 2).sub
    ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx)
  convert d using 1 <;> first | rfl | skip
  rw [show -sin x*sin x-cos x*cos x = -1 by nlinarith [Real.sin_sq_add_cos_sq x]]
  field_simp
  <;> ring

theorem rootPrimitive (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (powerPrimitive (1/2)) (√x) x := by
  rw [Real.sqrt_eq_rpow]
  have h := ((hasDerivAt_id' x).rpow_const (p := (1:ℝ)/2+1) (Or.inr (by norm_num))).div_const ((1:ℝ)/2+1)
  convert h using 1 <;> first | rfl | (norm_num <;> ring)

theorem exercise492 (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t => 2*t^2+powerPrimitive (1/2) t) (4*x+√x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul 2).add (rootPrimitive x hx) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise495 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => 4*powerPrimitive (1/2) t+powerPrimitive (1/4) t)
      (4*√x+x^((1:ℝ)/4)) x :=
  ((rootPrimitive x hx.le).const_mul 4).add (powerAt _ _ hx (by norm_num))

theorem exercise496 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => powerPrimitive (-1/3) t-powerPrimitive (2/3) t)
      (x^((-1:ℝ)/3)-x^((2:ℝ)/3)) x :=
  (powerAt _ _ hx (by norm_num)).sub (powerAt _ _ hx (by norm_num))

theorem exercise500 (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t => powerPrimitive (1/2) t+t^3/3+2) (√x+x^2) x := by
  convert ((rootPrimitive x hx).add (((hasDerivAt_id' x).pow 3).div_const 3)).add_const 2 using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise516 (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t => 2*t^2-powerPrimitive (1/2) t) (4*x-√x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul 2).sub (rootPrimitive x hx) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem initialValues :
    -cos 0+6 = 5 ∧ (-3/1+5:ℝ) = 2 ∧ (3/2-1/(2*1^2):ℝ) = 1 ∧
    powerPrimitive (1/2) 0+0^3/3+2 = 2 ∧ sin (π/4)+tan (π/4)+1 = 2+√2/2 ∧
    (0^4/4-8*0^3/3+8*0^2+0:ℝ) = 0 ∧ (-2/1-1^3/6+13/6:ℝ) = 0 := by
  norm_num [powerPrimitive,Real.zero_rpow,Real.sin_pi_div_four,Real.tan_pi_div_four]
  <;> ring

theorem zeroValues :
    (0^3/3+2*0:ℝ) = 0 ∧ 2*0^2-powerPrimitive (1/2) 0 = 0 ∧
    -cos 0+0^2+1 = 0 ∧ exp 0-1 = 0 ∧ (1-1/(0+1):ℝ) = 0 ∧
    -exp (-2*0)/2+0^3+1/2 = 0 := by norm_num [powerPrimitive,Real.zero_rpow]

theorem exercise504First (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 4) / 12) + (t ^ 2)))
      (x^3/3+2*x) x := by
  convert ((((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (12 : ℝ)) (by norm_num)).add ((hasDerivAt_id' x).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise504Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 3) / 3) + (2 * t)))
      (x^2+2) x := by
  convert ((((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).add ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise504Alternative (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 4) / 12) + (t ^ 2))+1) (x^3/3+2*x) x :=
  (exercise504First x).add_const 1

theorem exercise505First (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (-t)))
      (-exp (-x)) x := by
  convert (((hasDerivAt_id' x).neg).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise505Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(exp (-t))))
      (exp (-x)) x := by
  convert ((((hasDerivAt_id' x).neg).exp).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise505Alternative (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (-t))+1) (-exp (-x)) x :=
  (exercise505First x).add_const 1

theorem exercise506First (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) + ((t ^ 3) / 6)))
      (x+x^2/2) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).add (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (6 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise506Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + ((t ^ 2) / 2)))
      (1+x) x := by
  convert ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise506Alternative (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) + ((t ^ 3) / 6))+1) (x+x^2/2) x :=
  (exercise506First x).add_const 1

theorem exercise507First (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(sin t)))
      (-cos x) x := by
  convert (((hasDerivAt_id' x).sin).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise507Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(cos t)))
      (sin x) x := by
  convert (((hasDerivAt_id' x).cos).neg) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise507Third (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin t))
      (cos x) x := by
  convert ((hasDerivAt_id' x).sin) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise507Alternative (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(sin t))+1) (-cos x) x :=
  (exercise507First x).add_const 1

theorem exercise508First (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(exp ((-2) * t))) - (cos t)))
      (2*exp (-2*x)+sin x) x := by
  convert ((((((hasDerivAt_const x (2 : ℝ)).neg).mul (hasDerivAt_id' x)).exp).neg).sub ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise508Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2 * (exp ((-2) * t))) + (sin t)))
      (-4*exp (-2*x)+cos x) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).mul ((((hasDerivAt_const x (2 : ℝ)).neg).mul (hasDerivAt_id' x)).exp)).add ((hasDerivAt_id' x).sin)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise508Third (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-4) * (exp ((-2) * t))) + (cos t)))
      (8*exp (-2*x)-sin x) x := by
  convert ((((hasDerivAt_const x (4 : ℝ)).neg).mul ((((hasDerivAt_const x (2 : ℝ)).neg).mul (hasDerivAt_id' x)).exp)).add ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise508Alternative (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(exp ((-2) * t))) - (cos t))+1) (2*exp (-2*x)+sin x) x :=
  (exercise508First x).add_const 1


def speed (v a t : ℝ) := v+a*t
def position (v a t : ℝ) := v*t+a*t^2/2

theorem motion (v a t : ℝ) :
    HasDerivAt (position v a) (speed v a t) t ∧ HasDerivAt (speed v a) a t := by
  have i := hasDerivAt_id' t
  constructor
  · convert (i.const_mul v).add (((i.pow 2).const_mul a).div_const 2) using 1 <;>
      first | rfl | (unfold speed; norm_num; ring)
  · convert (i.const_mul a).const_add v using 1 <;> first | rfl | ring

theorem example54 : speed 88 (-15) (88/15) = 0 ∧ position 88 (-15) (88/15) = 3872/15 := by
  norm_num [speed,position]

theorem checkpoint53 : speed 44 (-15) (44/15) = 0 ∧ position 44 (-15) (44/15) = 968/15 := by
  norm_num [speed,position]

def feetPerSecond (mph : ℝ) := mph*5280/3600

theorem exercise509 (t : ℝ) : speed (feetPerSecond 40) (-10) t = 0 ↔ t = 88/15 := by
  unfold speed feetPerSecond
  constructor <;> intro h <;> linarith

theorem exercise510 : position (feetPerSecond 40) (-10) (88/15) = 7744/45 := by
  norm_num [position,feetPerSecond]

theorem exercise511 (t : ℝ) : speed 0 12 t = feetPerSecond 60 ↔ t = 22/3 := by
  unfold speed feetPerSecond
  constructor <;> intro h <;> linarith

theorem exercise512 : position 0 12 (22/3) = 968/3 := by norm_num [position]

theorem exercise513 (a : ℝ) : speed (feetPerSecond 75) a 8 = 0 ↔ a = -55/4 := by
  unfold speed feetPerSecond
  constructor <;> intro h <;> linarith

theorem exercise514 (a : ℝ) (ha : 0 < a) :
    speed 88 (-a) (88/a) = 0 ∧ (position 88 (-a) (88/a) < 450 ↔ 3872/450 < a) := by
  have h : position 88 (-a) (88/a) = 3872/a := by unfold position; field_simp; ring
  rw [h,div_lt_iff₀ ha,div_lt_iff₀ (by norm_num : (0:ℝ)<450)]
  unfold speed
  constructor
  · field_simp
    <;> ring
  · rw [mul_comm (450:ℝ)]

theorem exercise521 {f : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => 2*f t) (2*v) x := h.const_mul 2

theorem exercise522 : (∀ x : ℝ, HasDerivAt id (1:ℝ) x) ∧
    ¬ HasDerivAt (fun t : ℝ => id (2*t)) 1 0 := by
  refine ⟨fun x => hasDerivAt_id x, ?_⟩
  intro h
  have e := h.unique ((hasDerivAt_id' (0:ℝ)).const_mul 2)
  norm_num at e

theorem exercise523 : HasDerivAt id (1:ℝ) (0:ℝ) ∧
    ¬ HasDerivAt (fun t : ℝ => id t+1) (1+1) 0 := by
  refine ⟨hasDerivAt_id _,fun h => ?_⟩
  have e := h.unique ((hasDerivAt_id (0:ℝ)).add_const 1)
  norm_num at e

theorem exercise524 : HasDerivAt id (1:ℝ) (0:ℝ) ∧
    ¬ HasDerivAt (fun t : ℝ => (id t)^2) (1^2) 0 := by
  refine ⟨hasDerivAt_id _,fun h => ?_⟩
  have e := h.unique ((hasDerivAt_id (0:ℝ)).pow 2)
  norm_num at e

end PhysicsDegree.Applications.Antiderivatives
end
