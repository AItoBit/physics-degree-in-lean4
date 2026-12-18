import Limits.Precision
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
namespace PhysicsDegree.Derivatives.Review

open Real

theorem implicitZero {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a)
    (curve : ∀ᶠ t in 𝓝 a, f t = 0) : d = 0 := by
  have hc : HasDerivAt f 0 a := (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq curve
  exact h.unique hc


theorem exercise367 : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  intro h
  have t := h.hasDerivAt.tendsto_slope
  rw [slope_fun_def_field] at t
  simp only [abs_zero,sub_zero] at t
  exact PhysicsDegree.Limits.Precision.example43
    ⟨_,(PhysicsDegree.Limits.Precision.precise_iff _ _ _).mpr t⟩

theorem exercise368 : ¬ (∀ f : ℝ → ℝ, Continuous f →
    Differentiable ℝ f ∧ Continuous (deriv f)) :=
  fun h => exercise367 ((h _ continuous_id.abs).1 0)

theorem exercise369 : ∃ f : ℝ → ℝ, Continuous f ∧ ¬ DifferentiableAt ℝ f 0 :=
  ⟨_,continuous_id.abs,exercise367⟩

theorem exercise370 (f : ℝ → ℝ) (h : Differentiable ℝ f) : Continuous f := h.continuous

theorem exercise371Derivative (x : ℝ) (h1 : (x + 4) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt (t + 4)))
      (1/(2*√(x+4))) x := by
  convert (((hasDerivAt_id' x).add (hasDerivAt_const x (4 : ℝ))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise372Derivative (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (3 / t))
      (-3/x^2) x := by
  convert ((hasDerivAt_const x (3 : ℝ)).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise371 (x : ℝ) (h : -4 < x) :
    Tendsto (fun u : ℝ => u⁻¹*(√(x+u+4)-√(x+4))) (𝓝[≠] 0) (𝓝 (1/(2*√(x+4)))) :=
  (exercise371Derivative x (by linarith)).tendsto_slope_zero

theorem exercise372 (x : ℝ) (h : x ≠ 0) :
    Tendsto (fun u : ℝ => u⁻¹*(3/(x+u)-3/x)) (𝓝[≠] 0) (𝓝 (-3/x^2)) :=
  (exercise372Derivative x h).tendsto_slope_zero

theorem exercise373 (x : ℝ) (h1 : (x ^ 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((3 * (t ^ 3)) - (4 / (t ^ 2))))
      (9*x^2+8*x/(x^2)^2) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).sub ((hasDerivAt_const x (4 : ℝ)).div ((hasDerivAt_id' x).pow 2) h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise374 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((4 - (t ^ 2)) ^ 3))
      (-6*x*(4-x^2)^2) x := by
  convert (((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).pow 3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise375 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (sin t)))
      (exp (sin x)*cos x) x := by
  convert (((hasDerivAt_id' x).sin).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise376 (x : ℝ) (h1 : (x + 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (log (t + 2)))
      (1/(x+2)) x := by
  convert (((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))).log h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise377 (x : ℝ) (h1 : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) * (cos t)) + (t * (tan t))))
      (2*x*cos x-x^2*sin x+tan x+x*(1/cos x^2)) x := by
  convert ((((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).cos)).add ((hasDerivAt_id' x).mul ((Real.hasDerivAt_tan (x := x) h1).comp x (hasDerivAt_id' x)))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise378 (x : ℝ) (h1 : ((3 * (x ^ 2)) + 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt ((3 * (t ^ 2)) + 2)))
      (6*x/(2*√(3*x^2+2))) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_const x (2 : ℝ))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise379 (x : ℝ) (h2 : x ≠ -1) (h3 : x ≠ 1) :
    HasDerivAt (fun t : ℝ => ((t / 4) * (arcsin t)))
      ((((1 * 4 - x * 0) / 4^2) * (arcsin x) + (x / 4) * (1/√(1-x^2) * 1))) x := by
  convert (((hasDerivAt_id' x).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).mul ((Real.hasDerivAt_arcsin (x := x) h2 h3).comp x (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise381 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * (log t)) * (cos t)))
      ((log x+x*(1/x))*cos x-x*log x*sin x) x := by
  convert (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log h1)).mul ((hasDerivAt_id' x).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise382 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((3 * t) + 2) ^ 2))
      (18*x+12) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (2 : ℝ))).pow 2) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise382Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((18 * t) + 12))
      (18) x := by
  convert (((hasDerivAt_const x (18 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (12 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise383 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((4 : ℝ) ^ (t : ℝ)) + ((t ^ 2) * (sin t))))
      ((4:ℝ)^x*log 4+2*x*sin x+x^2*cos x) x := by
  convert (((hasDerivAt_const x (4 : ℝ)).rpow (hasDerivAt_id' x) (by norm_num)).add (((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).sin))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise383Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((4 : ℝ) ^ (t : ℝ)) * (log 4)) + ((2 * t) * (sin t))) + ((t ^ 2) * (cos t))))
      ((4:ℝ)^x*log 4^2 + 2*sin x+4*x*cos x-x^2*sin x) x := by
  convert (((((hasDerivAt_const x (4 : ℝ)).rpow (hasDerivAt_id' x) (by norm_num)).mul ((hasDerivAt_const x (4 : ℝ)).log (by norm_num))).add (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).sin))).add (((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).cos))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise384 :
    HasDerivAt (fun t : ℝ => ((arccos t) + t))
      (0) (0:ℝ) := by
  convert (((Real.hasDerivAt_arccos (x := (0:ℝ)) (by norm_num) (show (0:ℝ) ≠ 1 by norm_num)).comp (0:ℝ) (hasDerivAt_id' (0:ℝ))).add (hasDerivAt_id' (0:ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise385 :
    HasDerivAt (fun t : ℝ => ((t + (exp t)) - (1 / t)))
      (2+exp 1) (1:ℝ) := by
  convert (((hasDerivAt_id' (1:ℝ)).add ((hasDerivAt_id' (1:ℝ)).exp)).sub ((hasDerivAt_const (1:ℝ) (1 : ℝ)).div (hasDerivAt_id' (1:ℝ)) (show (1:ℝ) ≠ 0 by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise388 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1.9 + (2.9 * (cos ((π / 6) * t)))))
      (-2.9*sin (π/6*x)*(π/6)) x := by
  convert ((hasDerivAt_const x (1.9 : ℝ)).add ((hasDerivAt_const x (2.9 : ℝ)).mul ((((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (6 : ℝ)) (by norm_num)).mul (hasDerivAt_id' x)).cos))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise380 (y : ℝ → ℝ) (x m : ℝ) (hy : HasDerivAt y m x) 
    (curve : ∀ᶠ t in 𝓝 x, ((((t ^ 2) * (y t)) - ((y t) + 2)) - ((t * (y t)) * (sin t))) = 0) :
    (x^2-1-x*sin x)*m = y x*sin x+x*y x*cos x-2*x*y x := by
  have h : HasDerivAt (fun t : ℝ => ((((t ^ 2) * (y t)) - ((y t) + 2)) - ((t * (y t)) * (sin t))))
      (((((2 * x^1 * 1) * (y x) + (x ^ 2) * m) - (m + 0)) - ((1 * (y x) + x * m) * (sin x) + (x * (y x)) * (cos x * 1)))) x := by
    convert (((((hasDerivAt_id' x).pow 2).mul hy).sub (hy.add (hasDerivAt_const x (2 : ℝ)))).sub (((hasDerivAt_id' x).mul hy).mul ((hasDerivAt_id' x).sin))) using 1 <;> first | rfl | (norm_num <;> ring)
  have e := implicitZero h curve
  linarith only [e]

theorem exercise382Third (x : ℝ) : HasDerivAt (fun _ : ℝ => (18:ℝ)) 0 x :=
  hasDerivAt_const _ _

theorem exercise384Line (x : ℝ) : arccos 0+0+0*(x-0) = π/2 := by simp
theorem exercise385Line (x : ℝ) :
    1+exp 1-1/1+(2+exp 1)*(x-1) = (2+exp 1)*x-2 := by ring

/-- Slope signs on each rising and falling arc of the smooth sketch. -/
theorem exercise386 (f : ℝ → ℝ) (x m : ℝ) (h : HasDerivAt f m x) :
    ((∀ᶠ u in 𝓝[>] x, f x ≤ f u) → 0 ≤ m) ∧
    ((∀ᶠ u in 𝓝[>] x, f u ≤ f x) → m ≤ 0) := by
  have t := h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  rw [slope_fun_def_field] at t
  constructor
  · intro l
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin,l] with u hu e
    exact div_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (show x < u from hu).le)
  · intro l
    apply le_of_tendsto t
    filter_upwards [self_mem_nhdsWithin,l] with u hu e
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr (show x < u from hu).le)

def corner (t : ℝ) := if t < 0 then -4*t else t^2

theorem exercise387 (x : ℝ) :
    (x < 0 → HasDerivAt corner (-4) x) ∧ (0 < x → HasDerivAt corner (2*x) x) := by
  constructor
  · intro h
    have d : HasDerivAt (fun t : ℝ => -4*t) (-4) x := by
      simpa using (hasDerivAt_id' x).const_mul (-4)
    apply d.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with u hu
    exact if_pos (show u < 0 from hu)
  · intro h
    have d : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      convert (hasDerivAt_id' x).pow 2 using 1 <;> first | rfl | norm_num
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact if_neg (not_lt.mpr (show 0 < u from hu).le)

theorem exercise387Corner : ¬ DifferentiableAt ℝ corner 0 := by
  intro h
  have t := h.hasDerivAt.tendsto_slope
  rw [slope_fun_def_field, ← nhdsLT_sup_nhdsGT, tendsto_sup] at t
  have l : Tendsto (fun x => (corner x-corner 0)/(x-0)) (𝓝[<] 0) (𝓝 (-4)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have a : x < 0 := hx
    simp only [corner,if_pos a,lt_self_iff_false,if_false,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact (mul_div_cancel_right₀ (-4:ℝ) a.ne).symm
  have r : Tendsto (fun x => (corner x-corner 0)/(x-0)) (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have a : 0 < x := hx
    simp [corner,not_lt.mpr a.le,sq,mul_div_cancel_right₀ _ a.ne']
  have e := (tendsto_nhds_unique l t.1).trans (tendsto_nhds_unique t.2 r)
  norm_num at e

theorem exercise389 :
    HasDerivAt (fun t : ℝ => 1.9+2.9*cos (π/6*t)) (-29*π/60) 3 := by
  convert exercise388 3 using 1
  rw [show π/6*3 = π/2 by ring,Real.sin_pi_div_two]
  ring

/-- Centered estimates in miles per hour per hour. -/
theorem exercise390 : ((29+49)/2:ℝ) = 39 ∧ (145-115:ℝ)/(49-29) = 1.5 := by norm_num
theorem exercise391 : ((81+85)/2:ℝ) = 83 ∧ (95-125:ℝ)/(85-81) = -7.5 := by norm_num


/-- An interpolation of the sketch, with stationary points at 0 and ±2.4.
Only a qualitative derivative can be inferred from the unlabeled curve. -/
theorem exercise386Sketch (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2 + ((3 / 4) * (t ^ 3))) - ((5 / 64) * (t ^ 5))))
      (x^2*(144-25*x^2)/64) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).add (((hasDerivAt_const x (3 : ℝ)).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).mul ((hasDerivAt_id' x).pow 3))).sub (((hasDerivAt_const x (5 : ℝ)).div (hasDerivAt_const x (64 : ℝ)) (by norm_num)).mul ((hasDerivAt_id' x).pow 5))) using 1 <;>
    first | rfl | (norm_num <;> ring)


theorem exercise386Zeros (x : ℝ) :
    x^2*(144-25*x^2)/64 = 0 ↔ x=0 ∨ x= -2.4 ∨ x=2.4 := by
  rw [show 144-25*x^2 = (12+5*x)*(12-5*x) by ring]
  simp only [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  have a : (12+5*x = 0) ↔ x= -2.4 := by constructor <;> intro h <;> linarith
  have b : (12-5*x = 0) ↔ x=2.4 := by constructor <;> intro h <;> linarith
  simp [a,b]

end PhysicsDegree.Derivatives.Review
end
