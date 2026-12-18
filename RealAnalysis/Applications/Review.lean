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
namespace PhysicsDegree.Applications.Review

open Real Set

theorem exercise525 (f : ℝ → ℝ) (h : Differentiable ℝ f) (l : f (-1) = -6) (r : f 1 = 2) :
    ∃ c ∈ Ioo (-1:ℝ) 1, deriv f c = 4 := by
  obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope f (show (-1:ℝ)<1 by norm_num)
    h.continuous.continuousOn h.differentiableOn
  exact ⟨c,hc,by rw [e,l,r]; norm_num⟩

theorem exercise526 : HasDerivAt (fun t : ℝ => t^3) 0 0 ∧
    ∀ δ : ℝ, 0 < δ → ∃ x y : ℝ, |x| < δ ∧ |y| < δ ∧ x^3 < 0 ∧ 0 < y^3 := by
  constructor
  · convert (hasDerivAt_id' (0:ℝ)).pow 3 using 1 <;> first | rfl | norm_num
  · intro δ h
    refine ⟨-(δ/2),δ/2,?_,?_,?_,by positivity⟩
    · rw [abs_neg,abs_of_pos (by positivity : 0 < δ/2)]; linarith
    · rw [abs_of_pos (by positivity : 0 < δ/2)]; linarith
    · rw [show (-(δ/2))^3 = -((δ/2)^3) by ring]
      exact neg_lt_zero.mpr (by positivity)

theorem exercise527 (x : ℝ) :
    -exp (-x) < 0 ∧ HasDerivAt (fun t : ℝ => -exp (-t)) (exp (-x)) x ∧
    0 < exp (-x) ∧ HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
  have h := (hasDerivAt_id' x).neg.exp
  exact ⟨neg_lt_zero.mpr (Real.exp_pos _),by apply h.neg.congr_deriv; simp,Real.exp_pos _,by apply h.congr_deriv; simp⟩

theorem exercise528 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^3) (3*x^2) x ∧ HasDerivAt (fun t : ℝ => 3*t^2) (6*x) x ∧
    (x < 0 → 6*x < 0) ∧ (0 < x → 0 < 6*x) := by
  refine ⟨?_,?_,by intro h; linarith, by intro h; linarith⟩
  · convert (hasDerivAt_id' x).pow 3 using 1 <;> first | rfl | norm_num
  · convert ((hasDerivAt_id' x).pow 2).const_mul 3 using 1 <;> first | rfl | (norm_num <;> ring)

/-- A polynomial model for the crossings and the double zero in the drawing. -/
def slope529 (x : ℝ) := (x+2)*x*(x-2)^2*(x-4)

theorem exercise529 (x : ℝ) :
    (x < -2 → slope529 x < 0) ∧ (-2 < x → x < 0 → 0 < slope529 x) ∧
    (0 < x → x < 4 → x ≠ 2 → slope529 x < 0) ∧ (4 < x → 0 < slope529 x) ∧
    slope529 2 = 0 := by
  unfold slope529
  refine ⟨?_,?_,?_,?_,by norm_num⟩
  · intro l
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (sq_pos_of_ne_zero (by linarith))) (by linarith)
  · intro l u
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) u)
      (sq_pos_of_ne_zero (by linarith))) (by linarith)
  · intro l u n
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (sq_pos_of_ne_zero (by exact sub_ne_zero.mpr n))) (by linarith)
  · intro h
    have a : 0 < x := by linarith
    have b : 0 < x-4 := by linarith
    have c : 0 < x-2 := by linarith
    positivity

/-- An interpolation matching the order of turning points in the sketch. -/
theorem exercise530 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((((t ^ 6) / 6) - ((3 * (t ^ 5)) / 5)) - ((3 * (t ^ 4)) / 4)) + ((11 * (t ^ 3)) / 3)) - (3 * (t ^ 2))) + 1))
      ((x+2)*x*(x-1)^2*(x-3)) x := by
  convert ((((((((hasDerivAt_id' x).pow 6).div (hasDerivAt_const x (6 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 5)).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))).sub (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).div (hasDerivAt_const x (4 : ℝ)) (by norm_num))).add (((hasDerivAt_const x (11 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).sub ((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise531 (x : ℝ) (h1 : cos (π * x) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) + (tan (π * t))))
      (2*x+1/cos (π*x)^2*π) x := by
  convert (((hasDerivAt_id' x).pow 2).add ((Real.hasDerivAt_tan (x := (π * x)) h1).comp x ((hasDerivAt_const x (π : ℝ)).mul (hasDerivAt_id' x)))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise531Line (x : ℝ) :
    (1/4:ℝ)^2+tan (π*(1/4)) + (2*(1/4)+1/cos (π*(1/4))^2*π)*(x-1/4) =
      17/16+(1/2+2*π)*(x-1/4) := by
  rw [show π*(1/4) = π/4 by ring,Real.tan_pi_div_four,Real.cos_pi_div_four,div_pow,div_pow,
    Real.sq_sqrt (by norm_num)]
  ring

theorem exercise532 :
    HasDerivAt (fun t : ℝ => (((t ^ 2) - (5 * t)) - 6))
      (-1) (2:ℝ) := by
  convert ((((hasDerivAt_id' (2:ℝ)).pow 2).sub ((hasDerivAt_const (2:ℝ) (5 : ℝ)).mul (hasDerivAt_id' (2:ℝ)))).sub (hasDerivAt_const (2:ℝ) (6 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise532Differential : (-1:ℝ)*0.1 = -0.1 := by norm_num

theorem exercise533 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + ((sin t) ^ 2)))
      (1+2*sin x*cos x) x := by
  convert ((hasDerivAt_id' x).add (((hasDerivAt_id' x).sin).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise533Extrema (x : ℝ) (hx : x ∈ Icc 0 π) :
    0 ≤ x+sin x^2 ∧ x+sin x^2 ≤ π := by
  have h := hx.1
  have u := hx.2
  have l := Real.sin_nonneg_of_nonneg_of_le_pi h u
  have b : sin x ≤ π-x := by
    simpa using Real.sin_le (sub_nonneg.mpr u)
  exact ⟨by positivity,by nlinarith [Real.sin_le_one x]⟩

theorem exercise533Critical (x : ℝ) : 1+2*sin x*cos x = (sin x+cos x)^2 := by
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem exercise534 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((3 * (t ^ 4)) - (4 * (t ^ 3))) - (12 * (t ^ 2))) + 6))
      (12*x*(x+1)*(x-2)) x := by
  convert (((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).sub ((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 3))).sub ((hasDerivAt_const x (12 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add (hasDerivAt_const x (6 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

def quartic (x : ℝ) := 3*x^4-4*x^3-12*x^2+6

theorem exercise534Global (x : ℝ) (hx : x ∈ Icc (-3:ℝ) 3) :
    quartic 2 ≤ quartic x ∧ quartic x ≤ quartic (-3) := by
  have a : 0 ≤ 3*x^2+8*x+8 := by nlinarith [sq_nonneg (3*x+4)]
  have l := hx.1
  have u := hx.2
  have b : x^2 ≤ 9 := by nlinarith
  have c := mul_nonneg (show 0 ≤ 9-x^2 by linarith) (show 0 ≤ 3*x^2+15 by positivity)
  have e := mul_nonneg (show 0 ≤ x+3 by linarith) (show 0 ≤ x^2-3*x+9 by nlinarith [sq_nonneg (2*x-3)])
  unfold quartic
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (x-2)) a]

theorem exercise534Local (x : ℝ) (h : -2 ≤ x) (u : x ≤ 0) :
    quartic (-1) ≤ quartic x ∧ (x ≥ -1 → quartic x ≤ quartic 0) := by
  unfold quartic
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x+1)) (show 0 ≤ 3*x^2-10*x+5 by nlinarith)]
  · intro l
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 12+4*x-3*x^2 by nlinarith)]

theorem exercise535 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((3 * (t ^ 4)) - (8 * (t ^ 3))) - (18 * (t ^ 2))))
      (12*x*(x+1)*(x-3)) x := by
  convert ((((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 4)).sub ((hasDerivAt_const x (8 : ℝ)).mul ((hasDerivAt_id' x).pow 3))).sub ((hasDerivAt_const x (18 : ℝ)).mul ((hasDerivAt_id' x).pow 2))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise535Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((12 * t) * (t + 1)) * (t - 3)))
      (12*(3*x^2-4*x-3)) x := by
  convert ((((hasDerivAt_const x (12 : ℝ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ)))).mul ((hasDerivAt_id' x).sub (hasDerivAt_const x (3 : ℝ)))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise536 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + (sin (π * t))))
      (1+π*cos (π*x)) x := by
  convert ((hasDerivAt_id' x).add (((hasDerivAt_const x (π : ℝ)).mul (hasDerivAt_id' x)).sin)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise536Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + (π * (cos (π * t)))))
      (-π^2*sin (π*x)) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x (π : ℝ)).mul (((hasDerivAt_const x (π : ℝ)).mul (hasDerivAt_id' x)).cos))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise537 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (t - (sqrt t)))
      (1-1/(2*√x)) x := by
  convert ((hasDerivAt_id' x).sub ((hasDerivAt_id' x).sqrt h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise538 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin (3 * t)))
      (3*cos (3*x)) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sin) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise538Second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (3 * (cos (3 * t))))
      (-9*sin (3*x)) x := by
  convert ((hasDerivAt_const x (3 : ℝ)).mul (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).cos)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise537Minimum (x : ℝ) (h : 0 ≤ x) :
    -1/4 ≤ x-√x ∧ (x-√x = -1/4 ↔ x=1/4) := by
  have e := Real.sq_sqrt h
  have p := Real.sqrt_nonneg x
  constructor
  · nlinarith [sq_nonneg (√x-1/2)]
  · constructor <;> intro t <;> nlinarith [sq_nonneg (√x-1/2)]

theorem exercise539 :
    Tendsto (fun x : ℝ => 3*x*√(x^2+1)/√(x^4-1)) atTop (𝓝 3) := by
  have t : Tendsto (fun x : ℝ => 1-1/x^2) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    simpa [div_pow] using (h.pow 2).const_sub 1
  have s : Tendsto (fun x : ℝ => 3/√(1-1/x^2)) atTop (𝓝 3) := by
    have z := (tendsto_const_nhds (x := (3:ℝ))).div t.sqrt (by simp)
    rw [Real.sqrt_one, div_one] at z
    exact z
  apply s.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hp : 0 < x := by linarith
  have q : 0 < x^2-1 := by nlinarith
  have a : 1-1/x^2 = (x^2-1)/x^2 := by field_simp
  rw [a,Real.sqrt_div q.le,Real.sqrt_sq hp.le,
    show x^4-1 = (x^2+1)*(x^2-1) by ring,Real.sqrt_mul (by positivity)]
  have u := Real.sqrt_pos.mpr q
  have v := Real.sqrt_pos.mpr (show 0 < x^2+1 by positivity)
  field_simp

theorem exercise540 : Tendsto (fun x : ℝ => cos (1/x)) atTop (𝓝 1) := by
  simpa [Function.comp_def,one_div] using
    (Real.continuous_cos.continuousAt (x := 0)).tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))

theorem exercise541 :
    Tendsto (fun x : ℝ => (x-1)/sin (π*x)) (𝓝[≠] 1) (𝓝 (-1/π)) := by
  have h : HasDerivAt (fun x : ℝ => sin (π*x)) (-π) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).const_mul π).sin
  have t := h.tendsto_slope.inv₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  rw [slope_fun_def_field] at t
  simpa [neg_div,one_div] using t

theorem exercise542 :
    Tendsto (fun x : ℝ => (3*x)^(1/x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have c : Tendsto (fun x : ℝ => log 3 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have t : Tendsto (fun x : ℝ => exp (log 3/x+log x/x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (c.add h)
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_def_of_pos (by positivity),Real.log_mul (by norm_num) hx.ne']
  congr 1
  ring

def update (f d : ℝ → ℝ) (x : ℝ) := x-f x/d x

theorem exercise543 :
    let N := update (fun x => x^3+1) (fun x => 3*x^2)
    N 0.5 = -1 ∧ N (N 0.5) = -1 := by norm_num [update]

theorem exercise544 :
    let N := update (fun x => 1/(x+1)-1/2) (fun x => -1/(x+1)^2)
    N 0 = 1/2 ∧ N (N 0) = 7/8 := by norm_num [update]

theorem exercise545 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^((3:ℝ)/2)/(3/2)+1/t) (√x-1/x^2) x := by
  have h := ((hasDerivAt_id' x).rpow_const (p := (3:ℝ)/2) (Or.inl hx.ne')).div_const (3/2)
  rw [Real.sqrt_eq_rpow]
  convert h.add ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne') using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise546 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) + (6 * (sin t))) + 2))
      (2*x+6*cos x) x := by
  convert ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_const x (6 : ℝ)).mul ((hasDerivAt_id' x).sin))).add (hasDerivAt_const x (2 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)


theorem exercise546Initial : π^2+6*sin π+2 = π^2+2 := by simp

theorem exercise547 (x : ℝ) (h : x ≠ 0) (k : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => 1/(t*(t+1)^2)) (-(3*x+1)/(x^2*(x+1)^3)) x := by
  have i := hasDerivAt_id' x
  have d : HasDerivAt (fun t : ℝ => t*(t+1)^2) ((x+1)^2+x*(2*(x+1))) x := by
    convert i.mul ((i.add_const 1).pow 2) using 1 <;> first | rfl | (norm_num <;> ring)
  convert (hasDerivAt_const x (1:ℝ)).div d (mul_ne_zero h (pow_ne_zero 2 k)) using 1 <;>
    first | rfl | (field_simp <;> ring)

theorem exercise547Second (x : ℝ) (h : x ≠ 0) (k : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => -(3*t+1)/(t^2*(t+1)^3))
      ((12*x^2+8*x+2)/(x^3*(x+1)^4)) x := by
  have i := hasDerivAt_id' x
  have d : HasDerivAt (fun t : ℝ => t^2*(t+1)^3)
      (2*x*(x+1)^3+x^2*(3*(x+1)^2)) x := by
    convert (i.pow 2).mul ((i.add_const 1).pow 3) using 1 <;> first | rfl | (norm_num <;> ring)
  convert (((i.const_mul 3).add_const 1).neg).div d (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 3 k)) using 1 <;>
    first | rfl | (simp only [Pi.neg_apply]; field_simp <;> ring)

theorem exercise547Features (x : ℝ) (h : x ≠ 0) (k : x+1 ≠ 0) :
    1/(x*(x+1)^2) ≠ 0 ∧ (-(3*x+1)/(x^2*(x+1)^3) = 0 ↔ x= -1/3) ∧
    0 < 12*x^2+8*x+2 := by
  refine ⟨one_div_ne_zero (mul_ne_zero h (pow_ne_zero 2 k)),?_,by nlinarith [sq_nonneg (3*x+1)]⟩
  rw [div_eq_zero_iff,or_iff_left (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 3 k))]
  constructor <;> intro e <;> linarith

theorem exercise548 (x : ℝ) (h : x^2 < 4) :
    HasDerivAt (fun t : ℝ => t-√(4-t^2)) (1+x/√(4-x^2)) x := by
  have i := hasDerivAt_id' x
  have d : HasDerivAt (fun t : ℝ => 4-t^2) (-2*x) x := by
    convert (i.pow 2).const_sub 4 using 1 <;> first | rfl | (norm_num <;> ring)
  have p := Real.sqrt_pos.mpr (sub_pos.mpr h)
  convert i.sub (d.sqrt (sub_pos.mpr h).ne') using 1 <;> first | rfl | (field_simp <;> ring)

theorem exercise548Features (x : ℝ) (h : x^2 < 4) :
    (x-√(4-x^2) = 0 ↔ x = √2) ∧ (1+x/√(4-x^2) = 0 ↔ x = -√2) := by
  have p := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have q := Real.sq_sqrt (sub_pos.mpr h).le
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have a : 1+x/√(4-x^2) = 0 ↔ x = -√(4-x^2) := by
    rw [add_comm, ← eq_neg_iff_add_eq_zero,div_eq_iff p.ne']
    simp
  rw [a]
  constructor <;> constructor <;> intro e <;> nlinarith

theorem exercise549 (w h : ℝ → ℝ) (t dh : ℝ)
    (hw : HasDerivAt w (-0.25) t) (hh : HasDerivAt h dh t)
    (vol : HasDerivAt (fun u => w u^2*h u) (-2) t) (a : w t=2) (b : h t=1.5) :
    dh = -0.125 := by
  have e := vol.unique ((hw.pow 2).mul hh)
  simp [a,b] at e
  <;> linarith

theorem exercise550 (m v : ℝ → ℝ) (t : ℝ) (hm : HasDerivAt m (-10) t)
    (hv : HasDerivAt v 15 t) (a : m t=2000) (b : v t=5000) :
    HasDerivAt (fun u => m u*v u^2/2/1000000) 25 t := by
  convert ((hm.mul (hv.pow 2)).div_const 2).div_const 1000000 using 1 <;>
    first | rfl | (norm_num [a,b,Pi.pow_apply])

def angle (a b x : ℝ) := arctan (b/x) - arctan (a/x)

theorem angleIdentity (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    angle a b x = arctan ((b-a)*x/(x^2+a*b)) := by
  unfold angle
  rw [sub_eq_add_neg, ← Real.arctan_neg,Real.arctan_add (show b/x * -(a/x) < 1 by
    have := mul_neg_of_pos_of_neg (div_pos hb hx) (neg_lt_zero.mpr (div_pos ha hx)); linarith)]
  congr 1
  have u : 0 < 1-b/x * -(a/x) := by
    have := mul_neg_of_pos_of_neg (div_pos hb hx) (neg_lt_zero.mpr (div_pos ha hx)); linarith
  apply (div_eq_div_iff u.ne' (by positivity)).2
  field_simp <;> ring

theorem exercise551 (a b x : ℝ) (ha : 0 < a) (hab : a < b) (hx : 0 < x) :
    angle a b x ≤ angle a b (√(a*b)) := by
  have hb := ha.trans hab
  have hp := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [angleIdentity _ _ _ ha hb hx,angleIdentity _ _ _ ha hb hp]
  apply Real.arctan_mono
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e := Real.sq_sqrt (mul_pos ha hb).le
  have h : x*((√(a*b))^2+a*b) ≤ √(a*b)*(x^2+a*b) := by
    nlinarith [mul_nonneg hp.le (sq_nonneg (x-√(a*b))),congrArg (fun z : ℝ => z*x) e,
      congrArg (fun z : ℝ => z*√(a*b)) e]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)

def revenue (n : ℝ) := (1200-10*n)*(350+5*n)

theorem exercise552 (n : ℝ) :
    revenue n ≤ revenue 25 ∧ (1200-10*25:ℝ) = 950 ∧ (350+5*25:ℝ) = 475 ∧ revenue 25 = 451250 := by
  unfold revenue
  refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
  nlinarith [sq_nonneg (n-25)]

end PhysicsDegree.Applications.Review
end
