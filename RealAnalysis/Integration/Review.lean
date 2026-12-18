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
namespace PhysicsDegree.Integration.Review

open Real Set

theorem primitive {a b : ℝ} {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x)
    (c : Continuous f) : (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (c.intervalIntegrable _ _)

theorem accumulated {f : ℝ → ℝ} (c : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

/-- One right rectangle already disproves the proposed underestimate. -/
theorem exercise439 :
    let f : ℝ → ℝ := fun x => exp x
    (∀ x, 0 < f x ∧ 0 < deriv f x) ∧ (∫ x : ℝ in 0..1, f x) < (1-0)*f 1 := by
  refine ⟨fun x => ⟨Real.exp_pos x,?_⟩,?_⟩
  · rw [(Real.hasDerivAt_exp x).deriv]
    exact Real.exp_pos x
  · rw [primitive Real.hasDerivAt_exp Real.continuous_exp,Real.exp_zero]
    linarith

theorem exercise440 :
    (∫ _x : ℝ in 0..2, (1:ℝ)^2) ≠ (∫ _x : ℝ in 0..2, (1:ℝ))^2 := by
  norm_num [intervalIntegral.integral_const]

theorem exercise441 {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem exercise442 (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ F : ℝ → ℝ, ∀ x, HasDerivAt F (f x) x :=
  ⟨_,accumulated hf 0⟩

def leftFour (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  let d := (b-a)/4
  d*(f a+f (a+d)+f (a+2*d)+f (a+3*d))

def rightFour (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  let d := (b-a)/4
  d*(f (a+d)+f (a+2*d)+f (a+3*d)+f b)

theorem endpointGap (f : ℝ → ℝ) (a b : ℝ) :
    rightFour f a b - leftFour f a b = (b-a)/4*(f b-f a) := by
  unfold rightFour leftFour
  ring

theorem exercise443Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 3) - (t ^ 2)) + t))
      (3*x^2-2*x+1) x := by
  convert ((((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_id' x).pow 2)).add (hasDerivAt_id' x)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise444Primitive (x : ℝ) (h1 : ((x ^ 2) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t * (log ((t ^ 2) + 1))) - (2 * t)) + (2 * (arctan t))))
      (log (x^2+1)) x := by
  convert ((((hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))).log h1)).sub ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).arctan))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise445Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((-(t ^ 2)) * (cos t)) + ((2 * t) * (sin t))) + (2 * (cos t))))
      (x^2*sin x) x := by
  convert ((((((hasDerivAt_id' x).pow 2).neg).mul ((hasDerivAt_id' x).cos)).add (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).sin))).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).cos))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise446Primitive (x : ℝ) (hp : 0 < x) :
    HasDerivAt (fun t : ℝ => (((2 * ((sqrt t) ^ 3)) / 3) + (log t)))
      (√x+1/x) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).sqrt hp.ne').pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).add ((hasDerivAt_id' x).log hp.ne')) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise447Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 4) / 4) - ((2 * (t ^ 3)) / 3)) + (2 * (t ^ 2))))
      (x^3-2*x^2+4*x) x := by
  convert (((((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 2))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise448Primitive (x : ℝ) (hp : 0 < (1 + (6 * (x ^ 2)))) :
    HasDerivAt (fun t : ℝ => ((sqrt (1 + (6 * (t ^ 2)))) / 2))
      (3*x/√(1+6*x^2)) x := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x (6 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).sqrt hp.ne').div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise449Primitive (x : ℝ) (h1 : (cos (2 * x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (cos (2 * t))))
      (2/cos (2*x)*tan (2*x)) x := by
  rw [Real.tan_eq_sin_div_cos]
  convert ((hasDerivAt_const x (1 : ℝ)).div (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).cos) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise450Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(exp ((cos t) ^ 2))) / 2))
      (exp (cos x^2)*sin x*cos x) x := by
  convert ((((((hasDerivAt_id' x).cos).pow 2).exp).neg).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise451 (x : ℝ) (hn : x+4 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / (2 * ((t + 4) ^ 2))))
      (1/(x+4)^3) x := by
  have h1 : (2 * ((x + 4) ^ 2)) ≠ 0 := by positivity
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div ((hasDerivAt_const x (2 : ℝ)).mul (((hasDerivAt_id' x).add (hasDerivAt_const x (4 : ℝ))).pow 2)) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise452 (x : ℝ) (h1 : (x ^ 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((((t ^ 2) * (log (t ^ 2))) - (t ^ 2)) / 2))
      (x*log (x^2)) x := by
  have hn : x ≠ 0 := by intro e; simp [e] at h1
  convert (((((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).pow 2).log h1)).sub ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise453 (x : ℝ) (h1 : (x ^ 3) ≠ -1) (h2 : (x ^ 3) ≠ 1) :
    HasDerivAt (fun t : ℝ => ((4 * (arcsin (t ^ 3))) / 3))
      (4*x^2/√(1-x^6)) x := by
  rw [show x^6 = (x^3)^2 by ring]
  convert (((hasDerivAt_const x (4 : ℝ)).mul ((Real.hasDerivAt_arcsin (x := (x ^ 3)) h1 h2).comp x ((hasDerivAt_id' x).pow 3))).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise454 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((arctan (exp (2 * t))) / 2))
      (exp (2*x)/(1+exp (4*x))) x := by
  rw [show 4*x = 2*x+2*x by ring,Real.exp_add]
  convert (((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).exp).arctan).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise462Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((6400 * (t ^ 3)) / 3) - ((6505 * (t ^ 2)) / 2)) + (2686 * t)))
      (6400*x^2-6505*x+2686) x := by
  convert (((((hasDerivAt_const x (6400 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub (((hasDerivAt_const x (6505 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).add ((hasDerivAt_const x (2686 : ℝ)).mul (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise443 :
    let f := fun x : ℝ => 3*x^2-2*x+1
    leftFour f (-1) 1 = 21/4 ∧ rightFour f (-1) 1 = 13/4 ∧
    (∫ x : ℝ in (-1)..1, f x) = 4 := by
  dsimp
  rw [primitive exercise443Primitive (by fun_prop)]
  norm_num [leftFour,rightFour]

theorem exercise444 :
    let f := fun x : ℝ => log (x^2+1)
    let e := exp 1
    leftFour f 0 e = e/4*(f (e/4)+f (e/2)+f (3*e/4)) ∧
    rightFour f 0 e = leftFour f 0 e + e/4*f e ∧
    (∫ x : ℝ in 0..e, f x) = e*f e - 2*e + 2*arctan e := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp [leftFour]
    <;> ring_nf
  · have h := endpointGap (fun x : ℝ => log (x^2+1)) 0 (exp 1)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add,Real.log_one,sub_zero] at h
    linarith
  · rw [primitive (fun x => exercise444Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
    simp

theorem exercise445 :
    let f := fun x : ℝ => x^2*sin x
    leftFour f 0 π = π^3*(4+5*√2)/64 ∧ rightFour f 0 π = leftFour f 0 π ∧
    (∫ x : ℝ in 0..π, f x) = π^2-4 := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · unfold leftFour
    simp only [sub_zero,zero_add,show 2*(π/4) = π/2 by ring,show 3*(π/4) = π-π/4 by ring,
      Real.sin_pi_sub,Real.sin_pi_div_four,Real.sin_pi_div_two]
    ring
  · apply sub_eq_zero.mp
    rw [endpointGap]
    simp
  · rw [primitive exercise445Primitive (by fun_prop)]
    simp
    <;> ring

theorem exercise446 :
    let f := fun x : ℝ => √x+1/x
    leftFour f 1 4 = 3/4*(2+f (7/4)+f (5/2)+f (13/4)) ∧
    rightFour f 1 4 = leftFour f 1 4 + 3/16 ∧
    (∫ x : ℝ in 1..4, f x) = 14/3+log 4 := by
  have hs : √(4:ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  dsimp
  refine ⟨?_,?_,?_⟩
  · norm_num [leftFour]
  · have h := endpointGap (fun x : ℝ => √x+1/x) 1 4
    norm_num [hs] at h ⊢
    linarith
  · have hp (x : ℝ) (hx : x ∈ uIcc (1:ℝ) 4) : 0 < x := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 4)] at hx
      linarith [hx.1]
    have hc : ContinuousOn (fun x : ℝ => √x+1/x) (uIcc 1 4) :=
      continuous_sqrt.continuousOn.add (continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => exercise446Primitive x (hp x hx)) hc.intervalIntegrable]
    norm_num [hs]
    <;> ring

theorem exercise447 : (∫ x : ℝ in (-1)..1, x^3-2*x^2+4*x) = -4/3 := by
  rw [primitive exercise447Primitive (by fun_prop)]
  norm_num

theorem exercise448 : (∫ x : ℝ in 0..4, 3*x/√(1+6*x^2)) = (√97-1)/2 := by
  rw [primitive (fun x => exercise448Primitive x (by positivity)) (by fun_prop (disch := intros; positivity))]
  norm_num
  <;> ring

theorem exercise449 : (∫ x : ℝ in π/3..π/2, 2/cos (2*x)*tan (2*x)) = 1 := by
  have hp (x : ℝ) (hx : x ∈ uIcc (π/3) (π/2)) : cos (2*x) ≠ 0 := by
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π/3 ≤ π/2)] at hx
    have e : 0 < cos (2*x-π) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩
    rw [Real.cos_sub_pi] at e
    linarith
  have c : ContinuousOn (fun x : ℝ => 2/cos (2*x)*tan (2*x)) (uIcc (π/3) (π/2)) := by
    intro x hx
    have h : ContinuousAt (fun t : ℝ => 2*t) x := by fun_prop
    exact ((continuousAt_const.div (Real.continuous_cos.continuousAt.comp h) (hp x hx)).mul
      ((Real.continuousAt_tan.mpr (hp x hx)).comp h)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => exercise449Primitive x (hp x hx))
    c.intervalIntegrable,show 2*(π/2) = π by ring,show 2*(π/3) = π-π/3 by ring,
    Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi]
  norm_num

theorem exercise450 : (∫ x : ℝ in 0..π/4, exp (cos x^2)*sin x*cos x) =
    (exp 1-exp (1/2))/2 := by
  rw [primitive exercise450Primitive (by fun_prop),Real.cos_pi_div_four,Real.cos_zero,
    show (√2/2)^2 = (1:ℝ)/2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  ring

theorem exercise455 (x : ℝ) :
    HasDerivAt (fun y => ∫ t : ℝ in 0..y, sin t/√(1+t^2)) (sin x/√(1+x^2)) x :=
  accumulated (f := fun t => sin t/√(1+t^2)) (by fun_prop (disch := intros; positivity)) 0 x

theorem exercise456 (x : ℝ) (hx : |x^3| < 2) :
    HasDerivAt (fun y => ∫ t : ℝ in 1..y^3, √(4-t^2)) (√(4-x^6)*(3*x^2)) x := by
  apply ((accumulated (f := fun t => √(4-t^2)) (by fun_prop) 1 (x^3)).comp x (hasDerivAt_pow 3 x)).congr_deriv
  norm_num
  <;> ring_nf <;> simp

theorem exercise457 (x : ℝ) (h : 0 < x) :
    HasDerivAt (fun y => ∫ t : ℝ in 1..log y, 4*t+exp t) ((4*log x+x)/x) x := by
  apply ((accumulated (f := fun t => 4*t+exp t) (by fun_prop) 1 (log x)).comp x
    (Real.hasDerivAt_log h.ne')).congr_deriv
  rw [Real.exp_log h]
  ring

theorem exercise458 (x : ℝ) :
    HasDerivAt (fun y => ∫ t : ℝ in 0..cos y, exp (t^2)) (-sin x*exp (cos x^2)) x := by
  apply ((accumulated (f := fun t => exp (t^2)) (by fun_prop) 0 (cos x)).comp x
    (Real.hasDerivAt_cos x)).congr_deriv
  ring

theorem exercise459 (p : ℝ) :
    p-5468750-755495-73005-29768-918-177 = 12 ↔ p = 6328125 := by
  constructor <;> intro h <;> linarith

def ramCost (x : ℝ) := 8500000*exp (log 0.65*x)

theorem ramModel (x : ℝ) : ramCost x = 8500000*(0.65:ℝ)^x := by
  rw [ramCost,Real.rpow_def_of_pos (by norm_num)]

theorem ramAverage (a b : ℝ) :
    (∫ x in a..b, ramCost x)/(b-a) = (ramCost b-ramCost a)/(log 0.65*(b-a)) := by
  have k : log 0.65 ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have h (x : ℝ) : HasDerivAt (fun t => ramCost t/log 0.65) (ramCost x) x := by
    unfold ramCost
    apply ((((hasDerivAt_id' x).const_mul (log 0.65)).exp.const_mul 8500000).div_const _).congr_deriv
    field_simp
  rw [primitive h (by unfold ramCost; fun_prop)]
  rw [← sub_div,div_div]

theorem exercise460 : (∫ x : ℝ in 0..30, ramCost x)/30 =
    (ramCost 30-8500000)/(log 0.65*30) := by
  simpa [ramCost] using ramAverage 0 30

theorem exercise461 : (∫ x : ℝ in 25..30, ramCost x)/5 =
    (ramCost 30-ramCost 25)/(log 0.65*5) := by
  simpa only [show (30:ℝ)-25 = 5 by norm_num] using ramAverage 25 30

theorem exercise462Positive (t : ℝ) : 0 < 6400*t^2-6505*t+2686 := by
  nlinarith [sq_nonneg (12800*t-6505)]

theorem exercise462 : (∫ x : ℝ in 0..1/2, 6400*x^2-6505*x+2686) = 19117/24 := by
  rw [primitive exercise462Primitive (by fun_prop)]
  norm_num

theorem exercise463 : (∫ x : ℝ in 0..1/2, 6400*x^2-6505*x+2686)/(1/2) = 19117/12 := by
  rw [exercise462]
  norm_num

end PhysicsDegree.Integration.Review
end
