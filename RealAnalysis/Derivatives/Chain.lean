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
namespace PhysicsDegree.Derivatives.Chain

/-! ## Calculus Volume 1, §§3.5–3.6, PDF pp. 65–86

Angles are in radians. Negative powers in the exercises are represented
by reciprocals with explicit nonzero hypotheses. A tangent is given by
its point and slope. This determines its graph without numerical fitting.
-/

open Real

def secant (x : ℝ) := 1/cos x
def cosecant (x : ℝ) := 1/sin x
def cotangent (x : ℝ) := cos x/sin x

theorem law8 (x : ℝ) :
    HasDerivAt sin (cos x) x ∧ HasDerivAt cos (-sin x) x :=
  ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x⟩

/-- Prove the quotient formulas before using them in the chain rule. -/
theorem example42 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt tan (secant x ^ 2) x := by
  rw [show tan = (fun t => sin t/cos t) from funext (fun t => tan_eq_sin_div_cos t)]
  refine ((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hc).congr_deriv ?_
  unfold secant
  rw [div_pow, one_pow]
  congr 1
  linarith [Real.sin_sq_add_cos_sq x]

theorem checkpoint28 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt cotangent (-(cosecant x ^ 2)) x := by
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).congr_deriv ?_
  unfold cosecant
  rw [div_pow, one_pow, ← neg_div]
  congr 1
  linarith [Real.sin_sq_add_cos_sq x]

theorem exercise205 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t => cos t/sin t) (-(1/sin x)^2) x := checkpoint28 x hs

theorem exercise206 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt secant (secant x*tan x) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_cos x) hc).congr_deriv ?_
  unfold secant
  rw [tan_eq_sin_div_cos]
  ring

theorem exercise207 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt cosecant (-(cosecant x*cotangent x)) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_sin x) hs).congr_deriv ?_
  unfold cosecant cotangent
  ring

theorem law9 (x : ℝ) :
    (cos x ≠ 0 → HasDerivAt tan (secant x ^ 2) x ∧
      HasDerivAt secant (secant x*tan x) x) ∧
    (sin x ≠ 0 → HasDerivAt cotangent (-(cosecant x ^ 2)) x ∧
      HasDerivAt cosecant (-(cosecant x*cotangent x)) x) :=
  ⟨fun h => ⟨example42 x h, exercise206 x h⟩,
   fun h => ⟨checkpoint28 x h, exercise207 x h⟩⟩

/-- Equation 3.17, including points where the inner derivative is zero. -/
theorem chainRule {f g : ℝ → ℝ} {x u v : ℝ}
    (hf : HasDerivAt f u (g x)) (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => f (g t)) (u*v) x := hf.comp x hg

theorem tripleChain {f g h : ℝ → ℝ} {x u v w : ℝ}
    (hh : HasDerivAt h w (f (g x))) (hf : HasDerivAt f u (g x))
    (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => h (f (g t))) (w*u*v) x :=
  (hh.comp (g x) hf).comp x hg

/-- Equation 3.18, nonnegative integer powers. -/
theorem powerChain {g : ℝ → ℝ} {x v : ℝ} (hg : HasDerivAt g v x) (n : ℕ) :
    HasDerivAt (fun t => g t ^ n) (n*g x^(n-1)*v) x := hg.pow n

theorem law10 {g : ℝ → ℝ} {x v : ℝ} (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => sin (g t)) (cos (g x)*v) x ∧
    HasDerivAt (fun t => cos (g t)) (-sin (g x)*v) x ∧
    (cos (g x) ≠ 0 →
      HasDerivAt (fun t => tan (g t)) ((secant (g x))^2*v) x ∧
      HasDerivAt (fun t => secant (g t)) (secant (g x)*tan (g x)*v) x) ∧
    (sin (g x) ≠ 0 →
      HasDerivAt (fun t => cotangent (g t)) (-(cosecant (g x)^2)*v) x ∧
      HasDerivAt (fun t => cosecant (g t)) (-(cosecant (g x)*cotangent (g x))*v) x) :=
  ⟨hg.sin, hg.cos, fun h => ⟨(example42 _ h).comp x hg, (exercise206 _ h).comp x hg⟩,
    fun h => ⟨(checkpoint28 _ h).comp x hg, (exercise207 _ h).comp x hg⟩⟩

/-! Pointwise forms of the arithmetic rules keep nested derivative
calculations readable. -/

theorem addD {f g : ℝ → ℝ} {u v x : ℝ} (h : HasDerivAt f u x) (k : HasDerivAt g v x) :
    HasDerivAt (fun t => f t+g t) (u+v) x := h.add k

theorem subD {f g : ℝ → ℝ} {u v x : ℝ} (h : HasDerivAt f u x) (k : HasDerivAt g v x) :
    HasDerivAt (fun t => f t-g t) (u-v) x := h.sub k

theorem mulD {f g : ℝ → ℝ} {u v x : ℝ} (h : HasDerivAt f u x) (k : HasDerivAt g v x) :
    HasDerivAt (fun t => f t*g t) (u*g x+f x*v) x := h.mul k

theorem divD {f g : ℝ → ℝ} {u v x : ℝ} (h : HasDerivAt f u x) (k : HasDerivAt g v x)
    (nz : g x ≠ 0) : HasDerivAt (fun t => f t/g t) ((u*g x-f x*v)/g x^2) x :=
  h.div k nz

theorem tanD {f : ℝ → ℝ} {u x : ℝ} (h : HasDerivAt f u x) (hc : cos (f x) ≠ 0) :
    HasDerivAt (fun t => tan (f t)) ((secant (f x))^2*u) x := ((law10 h).2.2.1 hc).1

theorem secD {f : ℝ → ℝ} {u x : ℝ} (h : HasDerivAt f u x) (hc : cos (f x) ≠ 0) :
    HasDerivAt (fun t => secant (f t)) (secant (f x)*tan (f x)*u) x :=
  ((law10 h).2.2.1 hc).2

theorem cotD {f : ℝ → ℝ} {u x : ℝ} (h : HasDerivAt f u x) (hs : sin (f x) ≠ 0) :
    HasDerivAt (fun t => cotangent (f t)) (-(cosecant (f x)^2)*u) x :=
  ((law10 h).2.2.2 hs).1

theorem cscD {f : ℝ → ℝ} {u x : ℝ} (h : HasDerivAt f u x) (hs : sin (f x) ≠ 0) :
    HasDerivAt (fun t => cosecant (f t)) (-(cosecant (f x)*cotangent (f x))*u) x :=
  ((law10 h).2.2.2 hs).2

/-- A point-slope description of the entire tangent line. -/
def tangent (f : ℝ → ℝ) (a b m : ℝ) : Prop :=
  f a = b ∧ HasDerivAt f m a

theorem tangentEquation {f : ℝ → ℝ} {a b m : ℝ} (ht : tangent f a b m) :
    (fun t => b+m*(t-a)) a = f a ∧
    (∀ x, HasDerivAt (fun t => b+m*(t-a)) m x) := by
  refine ⟨by simp [ht.1], ?_⟩
  intro x
  simpa only [mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul m).const_add b

/-! ### Examples and checkpoints on pp. 67–72 -/

theorem example39 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((5*(t^3))*(sin t)))
      (15*x^2*sin x+5*x^3*cos x) x := by
  refine (mulD (mulD (hasDerivAt_const x (5 : ℝ)) (powerChain (hasDerivAt_id' x) 3)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem checkpoint25 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin t)*(cos t)))
      (cos x^2-sin x^2) x := by
  refine (mulD (hasDerivAt_id' x).sin (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem example40 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((cos t)/(4*(t^2))))
      ((-x*sin x-2*cos x)/(4*x^3)) x := by
  refine (divD (hasDerivAt_id' x).cos (mulD (hasDerivAt_const x (4 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (by positivity)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem checkpoint26 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (t/(cos t)))
      ((cos x+x*sin x)/cos x^2) x := by
  refine (divD (hasDerivAt_id' x) (hasDerivAt_id' x).cos hc).congr_deriv ?_
  norm_num <;> ring

theorem example41 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2*(sin t))-t))
      (2*cos x-1) x := by
  refine (subD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).sin) (hasDerivAt_id' x)).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint27 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((3*t)+(2*(cos t))))
      (3-2*sin x) x := by
  refine (addD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

theorem example44 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((cosecant t)+(t*(tan t))))
      (-cosecant x*cotangent x+tan x+x*secant x^2) x := by
  refine (addD (cscD (hasDerivAt_id' x) hs) (mulD (hasDerivAt_id' x) (tanD (hasDerivAt_id' x) hc))).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint29 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((2*(tan t))-(3*(cotangent t))))
      (2*secant x^2+3*cosecant x^2) x := by
  refine (subD (mulD (hasDerivAt_const x (2 : ℝ)) (tanD (hasDerivAt_id' x) hc)) (mulD (hasDerivAt_const x (3 : ℝ)) (cotD (hasDerivAt_id' x) hs))).congr_deriv ?_
  norm_num <;> ring

theorem example47 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2-(sin t)))
      (-cos x) x := by
  refine (subD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint33 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2*(sin t)))
      (2*cos x) x := by
  refine (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem cosineOnTurn {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2*π)
    (ha : 0 ≤ a) (hb : a ≤ π) :
    cos x = cos a ↔ x = a ∨ x = 2*π-a := by
  constructor
  · intro h
    by_cases small : x ≤ π
    · exact Or.inl (Real.injOn_cos ⟨hx, small⟩ ⟨ha, hb⟩ h)
    · have eq : 2*π-x = a := Real.injOn_cos
        ⟨by linarith, by linarith⟩ ⟨ha, hb⟩ (by rw [cos_two_pi_sub, h])
      exact Or.inr (by linarith)
  · rintro (rfl|rfl)
    · rfl
    · rw [cos_two_pi_sub]

theorem example41rest (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2*π) :
    deriv (fun t => 2*sin t-t) x = 0 ↔ x = π/3 ∨ x = 5*π/3 := by
  have hp := Real.pi_pos
  have roots := cosineOnTurn hx hu (by linarith : 0 ≤ π/3) (by linarith)
  rw [cos_pi_div_three, show 2*π-π/3 = 5*π/3 by ring] at roots
  rw [(example41 x).deriv, ← roots]
  constructor <;> intro h <;> linarith

theorem checkpoint27moving (x : ℝ) :
    0 < deriv (fun t => 3*t+2*cos t) x := by
  rw [(checkpoint27 x).deriv]
  linarith [Real.sin_le_one x]

theorem example43 : tangent cotangent (π/4) 1 (-2) := by
  have hs : sin (π/4) ≠ 0 := by rw [sin_pi_div_four]; positivity
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold cotangent
    rw [show cos (π/4) = sin (π/4) by rw [cos_pi_div_four, sin_pi_div_four], div_self hs]
  · refine (checkpoint28 _ hs).congr_deriv ?_
    unfold cosecant
    rw [sin_pi_div_four, div_pow, div_pow, sq]
    norm_num

theorem example43line (x : ℝ) : 1 + (-2)*(x-π/4) = -2*x+1+π/2 := by ring

theorem checkpoint30 : HasDerivAt tan (4/3) (π/6) := by
  refine (example42 (π/6) (by rw [cos_pi_div_six]; positivity)).congr_deriv ?_
  unfold secant
  rw [cos_pi_div_six, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Repeated ordinary differentiation, with the original function at order zero. -/
def derivativeAtOrder (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => deriv (derivativeAtOrder f n)

theorem example45 :
    derivativeAtOrder sin 1 = cos ∧
    derivativeAtOrder sin 2 = (fun x => -sin x) ∧
    derivativeAtOrder sin 3 = (fun x => -cos x) ∧
    derivativeAtOrder sin 4 = sin := by
  have a : derivativeAtOrder sin 1 = cos := Real.deriv_sin
  have b : derivativeAtOrder sin 2 = (fun x => -sin x) := by
    change deriv (derivativeAtOrder sin 1) = _
    rw [a, Real.deriv_cos']
  have c : derivativeAtOrder sin 3 = (fun x => -cos x) := by
    change deriv (derivativeAtOrder sin 2) = _
    rw [b]
    funext x
    exact (Real.hasDerivAt_sin x).neg.deriv
  refine ⟨a,b,c,?_⟩
  change deriv (derivativeAtOrder sin 3) = _
  rw [c]
  funext x
  exact ((Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _)).deriv

theorem shiftDerivative (f : ℝ → ℝ) (m n : ℕ) :
    derivativeAtOrder f (m+n) = derivativeAtOrder (derivativeAtOrder f m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, derivativeAtOrder, ih, derivativeAtOrder]

theorem sineCycle (n : ℕ) : derivativeAtOrder sin (4*n) = sin := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, shiftDerivative, ih, example45.2.2.2]

theorem checkpoint31 : derivativeAtOrder cos 4 = cos := by
  have h := shiftDerivative sin 1 4
  rw [example45.1] at h
  rw [← h]
  change deriv (derivativeAtOrder sin 4) = cos
  rw [example45.2.2.2, Real.deriv_sin]

theorem example46 : derivativeAtOrder sin 74 = (fun x => -sin x) := by
  rw [show 74 = 4*18+2 by norm_num, shiftDerivative, sineCycle, example45.2.1]

theorem checkpoint32 : derivativeAtOrder sin 59 = (fun x => -cos x) := by
  rw [show 59 = 4*14+3 by norm_num, shiftDerivative, sineCycle, example45.2.2.1]

/-- At π/4 the signs differ, so the particle slows down. -/
theorem example47motion :
    HasDerivAt (fun t => 2-sin t) (-(√2/2)) (π/4) ∧
    HasDerivAt (fun t => -cos t) (√2/2) (π/4) ∧ -(√2/2)*(√2/2) < 0 := by
  refine ⟨(example47 _).congr_deriv ?_, (Real.hasDerivAt_cos _).neg.congr_deriv ?_, ?_⟩
  · rw [cos_pi_div_four]
  · rw [neg_neg, sin_pi_div_four]
  · exact mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (by positivity)) (by positivity)

/-- At 5π/6 both derivatives are negative, so the block speeds up. -/
theorem checkpoint33motion :
    HasDerivAt (fun t => 2*sin t) (-√3) (5*π/6) ∧
    HasDerivAt (fun t => 2*cos t) (-1) (5*π/6) ∧ (-√3)*(-1) > 0 := by
  refine ⟨(checkpoint33 _).congr_deriv ?_,
    ((Real.hasDerivAt_cos _).const_mul 2).congr_deriv ?_, ?_⟩
  · rw [show 5*π/6 = π-π/6 by ring, cos_pi_sub, cos_pi_div_six]
    ring
  · rw [show 5*π/6 = π-π/6 by ring, sin_pi_sub, sin_pi_div_six]
    norm_num
  · rw [neg_mul_neg, mul_one]
    positivity

/-! ### Exercises 175–184, product and quotient rules -/

theorem exercise175 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t^2)-(secant t))+1))
      (2*x-secant x*tan x) x := by
  refine (addD (subD (powerChain (hasDerivAt_id' x) 2) (secD (hasDerivAt_id' x) hc)) (hasDerivAt_const x (1 : ℝ))).congr_deriv ?_
  norm_num <;> ring

theorem exercise176 (x : ℝ) (hs : sin x ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((3*(cosecant t))+(5/t)))
      (-3*cosecant x*cotangent x-5/x^2) x := by
  refine (addD (mulD (hasDerivAt_const x (3 : ℝ)) (cscD (hasDerivAt_id' x) hs)) (divD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x) hx)).congr_deriv ?_
  norm_num <;> ring

theorem exercise177 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t^2)*(cotangent t)))
      (2*x*cotangent x-x^2*cosecant x^2) x := by
  refine (mulD (powerChain (hasDerivAt_id' x) 2) (cotD (hasDerivAt_id' x) hs)).congr_deriv ?_
  norm_num <;> ring

theorem exercise178 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t-((t^3)*(sin t))))
      (1-3*x^2*sin x-x^3*cos x) x := by
  refine (subD (hasDerivAt_id' x) (mulD (powerChain (hasDerivAt_id' x) 3) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise179 (x : ℝ) (hc : cos x ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((secant t)/t))
      ((secant x*tan x*x-secant x)/x^2) x := by
  refine (divD (secD (hasDerivAt_id' x) hc) (hasDerivAt_id' x) hx).congr_deriv ?_
  norm_num <;> ring

theorem exercise180 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((sin t)*(tan t)))
      (cos x*tan x+sin x*secant x^2) x := by
  refine (mulD (hasDerivAt_id' x).sin (tanD (hasDerivAt_id' x) hc)).congr_deriv ?_
  norm_num <;> ring

theorem exercise181 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t+(cos t))*(1-(sin t))))
      ((1-sin x)^2-(x+cos x)*cos x) x := by
  refine (mulD (addD (hasDerivAt_id' x) (hasDerivAt_id' x).cos) (subD (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise182 (x : ℝ) (hc : cos x ≠ 0) (hd : 1-secant x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((tan t)/(1-(secant t))))
      ((secant x^2*(1-secant x)+tan x*(secant x*tan x))/(1-secant x)^2) x := by
  refine (divD (tanD (hasDerivAt_id' x) hc) (subD (hasDerivAt_const x (1 : ℝ)) (secD (hasDerivAt_id' x) hc)) hd).congr_deriv ?_
  norm_num <;> ring

theorem exercise183 (x : ℝ) (hs : sin x ≠ 0) (hd : 1+cotangent x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((1-(cotangent t))/(1+(cotangent t))))
      (2*cosecant x^2/(1+cotangent x)^2) x := by
  refine (divD (subD (hasDerivAt_const x (1 : ℝ)) (cotD (hasDerivAt_id' x) hs)) (addD (hasDerivAt_const x (1 : ℝ)) (cotD (hasDerivAt_id' x) hs)) hd).congr_deriv ?_
  norm_num <;> ring

theorem exercise184 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((cos t)*(1+(cosecant t))))
      (-sin x*(1+cosecant x)-cos x*cosecant x*cotangent x) x := by
  refine (mulD (hasDerivAt_id' x).cos (addD (hasDerivAt_const x (1 : ℝ)) (cscD (hasDerivAt_id' x) hs))).congr_deriv ?_
  norm_num <;> ring

/-! ### Tangent graphs. Use tangentEquation with each point and slope. -/

theorem exercise185 : tangent (fun x => -sin x) 0 0 (-1) := by
  refine ⟨by simp, (Real.hasDerivAt_sin 0).neg.congr_deriv ?_⟩
  simp

theorem exercise186 : tangent cosecant (π/2) 1 0 := by
  refine ⟨by simp [cosecant], (exercise207 _ (by simp)).congr_deriv ?_⟩
  simp [cotangent]

theorem exercise187 : tangent (fun x => 1+cos x) (3*π/2) 1 1 := by
  rw [show 3*π/2 = π/2+π by ring]
  refine ⟨by simp [cos_add_pi], ((Real.hasDerivAt_cos _).const_add 1).congr_deriv ?_⟩
  simp [sin_add_pi]

theorem exercise188 : tangent secant (π/4) (√2) (√2) := by
  have hc : cos (π/4) ≠ 0 := by rw [cos_pi_div_four]; positivity
  have val : secant (π/4) = √2 := by
    unfold secant
    apply (div_eq_iff hc).mpr
    rw [cos_pi_div_four]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨val, (exercise206 _ hc).congr_deriv ?_⟩
  rw [val, tan_pi_div_four, mul_one]

theorem exercise189 : tangent (fun x => x^2-tan x) 0 0 (-1) := by
  refine ⟨by simp, (subD (powerChain (hasDerivAt_id' (0 : ℝ)) 2)
    (example42 0 (by simp))).congr_deriv ?_⟩
  norm_num [secant]

theorem exercise190 : tangent (fun x => 5*cotangent x) (π/4) 5 (-10) := by
  refine ⟨by simp only [example43.1, mul_one], (example43.2.const_mul 5).congr_deriv ?_⟩
  norm_num

/-! ### Higher derivatives. Each successive formula differentiates the
preceding function. The following lemma identifies these local formulas
with a genuine second derivative on the original domain. -/

theorem nextDerivative {f v : ℝ → ℝ} {a x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, HasDerivAt f (v t) t) (k : HasDerivAt v a x) :
    HasDerivAt (deriv f) a x := by
  apply k.congr_of_eventuallyEq
  filter_upwards [h] with t ht using ht.deriv

theorem nearNonzero {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (h : f x ≠ 0) :
    ∀ᶠ t in 𝓝 x, f t ≠ 0 :=
  hf.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds
    (show f x ∈ ({0} : Set ℝ)ᶜ from h))

theorem exercise191first (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t*(sin t))-(cos t)))
      (2*sin x+x*cos x) x := by
  refine (subD (mulD (hasDerivAt_id' x) (hasDerivAt_id' x).sin) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise191second (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2*(sin t))+(t*(cos t))))
      (3*cos x-x*sin x) x := by
  refine (addD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).sin) (mulD (hasDerivAt_id' x) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

theorem exercise192second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((cos t)^2)-((sin t)^2)))
      (-4*sin x*cos x) x := by
  refine (subD (powerChain (hasDerivAt_id' x).cos 2) (powerChain (hasDerivAt_id' x).sin 2)).congr_deriv ?_
  norm_num <;> ring

theorem exercise193first (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t-((1/2)*(sin t))))
      (1-(1/2)*cos x) x := by
  refine (subD (hasDerivAt_id' x) (mulD (hasDerivAt_const x ((1/2) : ℝ)) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise193second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-((1/2)*(cos t))))
      ((1/2)*sin x) x := by
  refine (subD (hasDerivAt_const x (1 : ℝ)) (mulD (hasDerivAt_const x ((1/2) : ℝ)) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

theorem exercise194first (x : ℝ) (hx : x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((1/t)+(tan t)))
      (secant x^2-1/x^2) x := by
  refine (addD (divD (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) hx) (tanD (hasDerivAt_id' x) hc)).congr_deriv ?_
  norm_num <;> ring

theorem exercise194second (x : ℝ) (hx : x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((secant t)^2)-(1/(t^2))))
      (2*secant x^2*tan x+2/x^3) x := by
  refine (subD (powerChain (secD (hasDerivAt_id' x) hc) 2) (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (hasDerivAt_id' x) 2) (pow_ne_zero 2 hx))).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise195first (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => (2*(cosecant t)))
      (-2*cosecant x*cotangent x) x := by
  refine (mulD (hasDerivAt_const x (2 : ℝ)) (cscD (hasDerivAt_id' x) hs)).congr_deriv ?_
  norm_num <;> ring

theorem exercise195second (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((-2)*(cosecant t))*(cotangent t)))
      (2*cosecant x*(cotangent x^2+cosecant x^2)) x := by
  refine (mulD (mulD (hasDerivAt_const x (-2 : ℝ)) (cscD (hasDerivAt_id' x) hs)) (cotD (hasDerivAt_id' x) hs)).congr_deriv ?_
  norm_num <;> ring

theorem exercise196first (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((secant t)^2))
      (2*secant x^2*tan x) x := by
  refine (powerChain (secD (hasDerivAt_id' x) hc) 2).congr_deriv ?_
  norm_num <;> ring

theorem exercise196second (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((2*((secant t)^2))*(tan t)))
      (4*secant x^2*tan x^2+2*secant x^4) x := by
  refine (mulD (mulD (hasDerivAt_const x (2 : ℝ)) (powerChain (secD (hasDerivAt_id' x) hc) 2)) (tanD (hasDerivAt_id' x) hc)).congr_deriv ?_
  norm_num <;> ring

theorem exercise191 (x : ℝ) :
    HasDerivAt (deriv (fun t => t*sin t-cos t)) (3*cos x-x*sin x) x := by
  refine nextDerivative ?_ (exercise191second x)
  exact Filter.Eventually.of_forall exercise191first

theorem exercise192 (x : ℝ) :
    HasDerivAt (deriv (fun t => sin t*cos t)) (-4*sin x*cos x) x := by
  refine nextDerivative ?_ (exercise192second x)
  exact Filter.Eventually.of_forall checkpoint25

theorem exercise193 (x : ℝ) :
    HasDerivAt (deriv (fun t => t-(1/2)*sin t)) ((1/2)*sin x) x := by
  refine nextDerivative ?_ (exercise193second x)
  exact Filter.Eventually.of_forall exercise193first

theorem exercise194 (x : ℝ) (hx : x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (deriv (fun t => 1/t+tan t)) (2*secant x^2*tan x+2/x^3) x := by
  refine nextDerivative ?_ (exercise194second x hx hc)
  filter_upwards [nearNonzero continuousAt_id hx,
    nearNonzero Real.continuous_cos.continuousAt hc] with t hxt hct
  exact exercise194first t hxt hct

theorem exercise195 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (deriv (fun t => 2*cosecant t)) (2*cosecant x*(cotangent x^2+cosecant x^2)) x := by
  refine nextDerivative ?_ (exercise195second x hs)
  filter_upwards [nearNonzero Real.continuous_sin.continuousAt hs] with t hst
  exact exercise195first t hst

theorem exercise196 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (deriv (fun t => secant t^2)) (4*secant x^2*tan x^2+2*secant x^4) x := by
  refine nextDerivative ?_ (exercise196second x hc)
  filter_upwards [nearNonzero Real.continuous_cos.continuousAt hc] with t hct
  exact exercise196first t hct

theorem exercise197slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-3)*(sin t))*(cos t)))
      (-3*(cos x^2-sin x^2)) x := by
  refine (mulD (mulD (hasDerivAt_const x (-3 : ℝ)) (hasDerivAt_id' x).sin) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise198slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t-(2*(cos t))))
      (1+2*sin x) x := by
  refine (subD (hasDerivAt_id' x) (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

theorem exercise200 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-6)*(cos t)))
      (6*sin x) x := by
  refine (mulD (hasDerivAt_const x (-6 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise201slope (x : ℝ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => ((a*(cos t))+(b*(sin t))))
      (-a*sin x+b*cos x) x := by
  refine (addD (mulD (hasDerivAt_const x (a : ℝ)) (hasDerivAt_id' x).cos) (mulD (hasDerivAt_const x (b : ℝ)) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise202velocity (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-5)*(cos t)))
      (5*sin x) x := by
  refine (mulD (hasDerivAt_const x (-5 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise202acceleration (x : ℝ) :
    HasDerivAt (fun t : ℝ => (5*(sin t)))
      (5*cos x) x := by
  refine (mulD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem exercise203rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (10+(5*(sin t))))
      (5*cos x) x := by
  refine (addD (hasDerivAt_const x (10 : ℝ)) (mulD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise204rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (0.5+(0.3*(cos t))))
      (-0.3*sin x) x := by
  refine (addD (hasDerivAt_const x (0.5 : ℝ)) (mulD (hasDerivAt_const x (0.3 : ℝ)) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

/-- All horizontal tangents, without a restriction to a single turn. -/
theorem exercise197 (x : ℝ) :
    deriv (fun t => -3*sin t*cos t) x = 0 ↔
      ∃ n : ℤ, x = π/4+n*π/2 := by
  have eq : sin (2*x-π/2) = -(cos x^2-sin x^2) := by
    rw [sin_sub_pi_div_two, cos_two_mul]
    linarith [sin_sq_add_cos_sq x]
  rw [(exercise197slope x).deriv]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp
      (show sin (2*x-π/2) = 0 by linarith)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have z : sin (2*x-π/2) = 0 := Real.sin_eq_zero_iff.mpr ⟨n, by linarith⟩
    linarith

theorem exercise198 (x : ℝ) (lo : 0 < x) (hi : x < 2*π) :
    deriv (fun t => t-2*cos t) x = 2 ↔ x = π/6 ∨ x = 5*π/6 := by
  rw [(exercise198slope x).deriv]
  have hp := Real.pi_pos
  constructor
  · intro h
    by_cases small : x ≤ π/2
    · left
      apply Real.injOn_sin ⟨by linarith, small⟩ ⟨by linarith, by linarith⟩
      rw [sin_pi_div_six]
      linarith
    · have eq : cos (x-π/2) = cos (π/3) := by
        rw [cos_sub_pi_div_two, cos_pi_div_three]
        linarith
      rcases (cosineOnTurn (by linarith : 0 ≤ x-π/2) (by linarith)
        (by linarith : 0 ≤ π/3) (by linarith)).mp eq with e|e <;> right <;> linarith
  · rintro (rfl|rfl)
    · rw [sin_pi_div_six]; norm_num
    · rw [show 5*π/6 = π-π/6 by ring, sin_pi_sub, sin_pi_div_six]; norm_num

theorem exercise199 (x : ℝ) (lo : 0 < x) (hi : x < 2*π) (hs : sin x ≠ 0) :
    deriv cotangent x = -2 ↔
      (x = π/4 ∨ x = 7*π/4) ∨ (x = 3*π/4 ∨ x = 5*π/4) := by
  have hp := Real.pi_pos
  have a := cosineOnTurn lo.le hi.le (by linarith : 0 ≤ π/4) (by linarith)
  have b := cosineOnTurn lo.le hi.le (by linarith : 0 ≤ 3*π/4) (by linarith)
  rw [show 2*π-π/4 = 7*π/4 by ring] at a
  rw [show 2*π-3*π/4 = 5*π/4 by ring] at b
  rw [← a, ← b, cos_pi_div_four, show 3*π/4 = π-π/4 by ring, cos_pi_sub,
    cos_pi_div_four, (checkpoint28 x hs).deriv, cosecant, neg_inj, div_pow,
    div_eq_iff (pow_ne_zero 2 hs)]
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have unit := sin_sq_add_cos_sq x
  constructor
  · intro h
    have z : (cos x-√2/2)*(cos x-(-(√2/2))) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp z
  · rintro (h|h) <;> rw [h] at unit <;> linarith

theorem exercise199ordinates :
    cotangent (π/4) = 1 ∧ cotangent (3*π/4) = -1 ∧
    cotangent (5*π/4) = 1 ∧ cotangent (7*π/4) = -1 := by
  have h := example43.1
  unfold cotangent at *
  rw [show 3*π/4 = π-π/4 by ring, show 5*π/4 = π/4+π by ring,
    show 7*π/4 = 2*π-π/4 by ring, cos_pi_sub, sin_pi_sub, cos_add_pi, sin_add_pi,
    cos_two_pi_sub, sin_two_pi_sub]
  simp [neg_div, div_neg, h]

/-- Instantaneous velocity in inches per second, about −5.75. -/
theorem exercise200value : HasDerivAt (fun t => -6*cos t) (6*sin 5) 5 :=
  exercise200 5

theorem exercise201 (a b : ℝ) (start : a*cos 0+b*sin 0 = 0)
    (rate : HasDerivAt (fun t => a*cos t+b*sin t) 3 0) :
    a = 0 ∧ b = 3 := by
  have eq := (exercise201slope 0 a b).unique rate
  simp at start eq
  exact ⟨start, eq⟩

/-- All three graphs use the same time axis over [0,2π]. -/
theorem exercise202 :
    Function.Periodic (fun t => -5*cos t) (2*π) ∧
    Function.Periodic (fun t => 5*sin t) (2*π) ∧
    Function.Periodic (fun t => 5*cos t) (2*π) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 2*π → (5*sin t = 0 ↔ t = 0 ∨ t = π ∨ t = 2*π)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; simp only [cos_add_two_pi]
  · intro t; simp only [sin_add_two_pi]
  · intro t; simp only [cos_add_two_pi]
  · intro t hl hu
    have hp := Real.pi_pos
    constructor
    · intro h
      have z : sin t = 0 := by linarith
      by_cases endpt : t = 2*π
      · exact Or.inr (Or.inr endpt)
      by_cases low : t < π
      · have u := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < t) low).mp z
        exact Or.inl u
      · have hz : sin (t-π) = 0 := by rw [sin_sub_pi,z,neg_zero]
        have eq := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < t-π)
          (by linarith [lt_of_le_of_ne hu endpt])).mp hz
        exact Or.inr (Or.inl (by linarith))
    · rintro (rfl|rfl|rfl) <;> simp

/-- Hours after opening where the sales model has positive derivative. -/
theorem exercise203 (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 12) :
    0 < deriv (fun t => 10+5*sin t) x ↔
      x < π/2 ∨ (3*π/2 < x ∧ x < 5*π/2) ∨ 7*π/2 < x := by
  rw [(exercise203rate x).deriv]
  have hp := Real.pi_gt_d2
  constructor
  · intro h
    by_cases first : x < π/2
    · exact Or.inl first
    by_cases second : x ≤ 3*π/2
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith : π/2 ≤ x) (by linarith)]
    by_cases third : x < 5*π/2
    · exact Or.inr (Or.inl ⟨by linarith, third⟩)
    right; right
    by_contra! hlast
    have neg := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith : π/2 ≤ x-2*π) (by linarith)
    rw [cos_sub_two_pi] at neg
    linarith
  · rintro (h|⟨a,b⟩|h)
    · exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩)
    · have pos : 0 < cos (x-2*π) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [cos_sub_two_pi] at pos
      linarith
    · have pos : 0 < cos (x-2*π-2*π) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [cos_sub_two_pi, cos_sub_two_pi] at pos
      linarith

/-- Months since January, over the first twelve months. -/
theorem exercise204 (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 12) :
    deriv (fun t => 0.5+0.3*cos t) x < 0 ↔
      (0 < x ∧ x < π) ∨ (2*π < x ∧ x < 3*π) := by
  rw [(exercise204rate x).deriv]
  have hp := Real.pi_gt_d2
  constructor
  · intro h
    have pos : 0 < sin x := by linarith
    by_cases first : x < π
    · left
      refine ⟨?_, first⟩
      exact lt_of_le_of_ne lo (by intro he; rw [← he, sin_zero] at pos; linarith)
    by_cases second : x ≤ 2*π
    · have n := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : x-2*π ≤ 0) (by linarith)
      rw [sin_sub_two_pi] at n
      linarith
    right
    refine ⟨by linarith, ?_⟩
    by_contra! hlast
    have n := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : x-2*π-2*π ≤ 0) (by linarith)
    rw [sin_sub_two_pi, sin_sub_two_pi] at n
    linarith
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · linarith [Real.sin_pos_of_pos_of_lt_pi a b]
    · have pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x-2*π) (by linarith)
      rw [sin_sub_two_pi] at pos
      linarith

/-- Reconstruct the derivative at an arbitrary point from the two
difference quotients at zero and the cosine addition formula. -/
theorem exercise208 (x : ℝ) : HasDerivAt cos (-sin x) x := by
  have hc : Tendsto (fun h : ℝ => h⁻¹*(cos h-1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_cos 0)
  have hs : Tendsto (fun h : ℝ => h⁻¹*sin h) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have lim := (hc.const_mul (cos x)).sub (hs.const_mul (sin x))
  rw [mul_zero, mul_one, zero_sub] at lim
  apply lim.congr'
  filter_upwards with h
  simp only [smul_eq_mul, cos_add]
  ring

theorem exercise209first (x : ℝ) :
    HasDerivAt (fun t : ℝ => (3*(cos t)))
      (-3*sin x) x := by
  refine (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise209second (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-3)*(sin t)))
      (-3*cos x) x := by
  refine (mulD (hasDerivAt_const x (-3 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem exercise209third (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-3)*(cos t)))
      (3*sin x) x := by
  refine (mulD (hasDerivAt_const x (-3 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise210first (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((3*(sin t))+((t^2)*(cos t))))
      (3*cos x+2*x*cos x-x^2*sin x) x := by
  refine (addD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x).sin) (mulD (powerChain (hasDerivAt_id' x) 2) (hasDerivAt_id' x).cos)).congr_deriv ?_
  norm_num <;> ring

theorem exercise210second (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((3*(cos t))+((2*t)*(cos t)))-((t^2)*(sin t))))
      (-3*sin x+2*cos x-4*x*sin x-x^2*cos x) x := by
  refine (subD (addD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x).cos) (mulD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_id' x).cos)) (mulD (powerChain (hasDerivAt_id' x) 2) (hasDerivAt_id' x).sin)).congr_deriv ?_
  norm_num <;> ring

theorem exercise211first (x : ℝ) :
    HasDerivAt (fun t : ℝ => (5*(cos t)))
      (-5*sin x) x := by
  refine (mulD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise211second (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-5)*(sin t)))
      (-5*cos x) x := by
  refine (mulD (hasDerivAt_const x (-5 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem exercise211third (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-5)*(cos t)))
      (5*sin x) x := by
  refine (mulD (hasDerivAt_const x (-5 : ℝ)) (hasDerivAt_id' x).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise211fourth (x : ℝ) :
    HasDerivAt (fun t : ℝ => (5*(sin t)))
      (5*cos x) x := by
  refine (mulD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x).sin).congr_deriv ?_
  norm_num <;> ring

theorem exercise212first (x : ℝ) (hc : cos x ≠ 0) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((secant t)+(cotangent t)))
      (secant x*tan x-cosecant x^2) x := by
  refine (addD (secD (hasDerivAt_id' x) hc) (cotD (hasDerivAt_id' x) hs)).congr_deriv ?_
  norm_num <;> ring

theorem exercise212second (x : ℝ) (hc : cos x ≠ 0) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((secant t)*(tan t))-((cosecant t)^2)))
      (secant x*tan x^2+secant x^3+2*cosecant x^2*cotangent x) x := by
  refine (subD (mulD (secD (hasDerivAt_id' x) hc) (tanD (hasDerivAt_id' x) hc)) (powerChain (cscD (hasDerivAt_id' x) hs) 2)).congr_deriv ?_
  norm_num <;> ring

theorem exercise213first (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t^10)-(secant t)))
      (10*x^9-secant x*tan x) x := by
  refine (subD (powerChain (hasDerivAt_id' x) 10) (secD (hasDerivAt_id' x) hc)).congr_deriv ?_
  norm_num <;> ring

theorem exercise213second (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((10*(t^9))-((secant t)*(tan t))))
      (90*x^8-secant x*tan x^2-secant x^3) x := by
  refine (subD (mulD (hasDerivAt_const x (10 : ℝ)) (powerChain (hasDerivAt_id' x) 9)) (mulD (secD (hasDerivAt_id' x) hc) (tanD (hasDerivAt_id' x) hc))).congr_deriv ?_
  norm_num <;> ring

theorem exercise213third (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((90*(t^8))-((secant t)*((tan t)^2)))-((secant t)^3)))
      (720*x^7-secant x*tan x^3-5*secant x^3*tan x) x := by
  refine (subD (subD (mulD (hasDerivAt_const x (90 : ℝ)) (powerChain (hasDerivAt_id' x) 8)) (mulD (secD (hasDerivAt_id' x) hc) (powerChain (tanD (hasDerivAt_id' x) hc) 2))) (powerChain (secD (hasDerivAt_id' x) hc) 3)).congr_deriv ?_
  norm_num <;> ring

theorem exercise209 (x : ℝ) :
    HasDerivAt (deriv (deriv (fun t => 3*cos t))) (3*sin x) x := by
  refine nextDerivative ?_ (exercise209third x)
  exact Filter.Eventually.of_forall (fun t =>
    nextDerivative (Filter.Eventually.of_forall exercise209first) (exercise209second t))

theorem exercise210 (x : ℝ) :
    HasDerivAt (deriv (fun t => 3*sin t+t^2*cos t))
      (-3*sin x+2*cos x-4*x*sin x-x^2*cos x) x :=
  nextDerivative (Filter.Eventually.of_forall exercise210first) (exercise210second x)

theorem exercise211 (x : ℝ) :
    HasDerivAt (deriv (deriv (deriv (fun t => 5*cos t)))) (5*cos x) x := by
  refine nextDerivative ?_ (exercise211fourth x)
  apply Filter.Eventually.of_forall
  intro u
  refine nextDerivative ?_ (exercise211third u)
  exact Filter.Eventually.of_forall (fun t =>
    nextDerivative (Filter.Eventually.of_forall exercise211first) (exercise211second t))

theorem exercise212 (x : ℝ) (hc : cos x ≠ 0) (hs : sin x ≠ 0) :
    HasDerivAt (deriv (fun t => secant t+cotangent t))
      (secant x*tan x^2+secant x^3+2*cosecant x^2*cotangent x) x := by
  refine nextDerivative ?_ (exercise212second x hc hs)
  filter_upwards [nearNonzero Real.continuous_cos.continuousAt hc,
    nearNonzero Real.continuous_sin.continuousAt hs] with t h g
  exact exercise212first t h g

theorem exercise213 (x : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (deriv (deriv (fun t => t^10-secant t)))
      (720*x^7-secant x*tan x^3-5*secant x^3*tan x) x := by
  refine nextDerivative ?_ (exercise213third x hc)
  filter_upwards [nearNonzero Real.continuous_cos.continuousAt hc] with t h
  refine nextDerivative ?_ (exercise213second t h)
  filter_upwards [nearNonzero Real.continuous_cos.continuousAt h] with z hz
  exact exercise213first z hz

/-! ### Chain rule examples, pp. 77–84 -/

theorem example48 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1/(((3*(t^2))+1)^2)))
      (-12*x/(3*x^2+1)^3) x := by
  refine (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (addD (mulD (hasDerivAt_const x (3 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (hasDerivAt_const x (1 : ℝ))) 2) (by positivity)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem checkpoint34 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((2*(t^3))+(2*t))-1)^4))
      (4*(2*x^3+2*x-1)^3*(6*x^2+2)) x := by
  refine (powerChain (subD (addD (mulD (hasDerivAt_const x (2 : ℝ)) (powerChain (hasDerivAt_id' x) 3)) (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) 4).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem example49 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin t)^3))
      (3*sin x^2*cos x) x := by
  refine (powerChain (hasDerivAt_id' x).sin 3).congr_deriv ?_
  norm_num <;> ring

theorem example50slope (x : ℝ) (hd : 3*x-5 ≠ 0) :
    HasDerivAt (fun t : ℝ => (1/(((3*t)-5)^2)))
      (-6/(3*x-5)^3) x := by
  refine (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (subD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (5 : ℝ))) 2) (pow_ne_zero 2 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem checkpoint35slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t^2)-2)^3))
      (6*x*(x^2-2)^2) x := by
  refine (powerChain (subD (powerChain (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ))) 3).congr_deriv ?_
  norm_num <;> ring

theorem example52 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (cos (5*(t^2))))
      (-10*x*sin (5*x^2)) x := by
  refine (mulD (hasDerivAt_const x (5 : ℝ)) (powerChain (hasDerivAt_id' x) 2)).cos.congr_deriv ?_
  norm_num <;> ring

theorem example53 (x : ℝ) (hc : cos (4*x^5+2*x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (secant ((4*(t^5))+(2*t))))
      ((20*x^4+2)*secant (4*x^5+2*x)*tan (4*x^5+2*x)) x := by
  refine (secD (addD (mulD (hasDerivAt_const x (4 : ℝ)) (powerChain (hasDerivAt_id' x) 5)) (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) hc).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint36 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin ((7*t)+2)))
      (7*cos (7*x+2)) x := by
  refine (addD (mulD (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))).sin.congr_deriv ?_
  norm_num <;> ring

theorem example54 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((2*t)+1)^5)*(((3*t)-2)^7)))
      ((2*x+1)^4*(3*x-2)^6*(72*x+1)) x := by
  refine (mulD (powerChain (addD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) 5) (powerChain (subD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) 7)).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint37 (x : ℝ) (hd : 2*x+3 ≠ 0) :
    HasDerivAt (fun t : ℝ => (t/(((2*t)+3)^3)))
      ((3-4*x)/(2*x+3)^4) x := by
  refine (divD (hasDerivAt_id' x) (powerChain (addD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (3 : ℝ))) 3) (pow_ne_zero 3 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem example55 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((cos ((7*(t^2))+1))^4))
      (-56*x*sin (7*x^2+1)*cos (7*x^2+1)^3) x := by
  refine (powerChain (addD (mulD (hasDerivAt_const x (7 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (hasDerivAt_const x (1 : ℝ))).cos 4).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint38 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin (t^3))^6))
      (18*x^2*sin (x^3)^5*cos (x^3)) x := by
  refine (powerChain (powerChain (hasDerivAt_id' x) 3).sin 6).congr_deriv ?_
  norm_num <;> ring

theorem example56rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin (2*t))+(cos (3*t))))
      (2*cos (2*x)-3*sin (3*x)) x := by
  refine (addD (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)).sin (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)).cos).congr_deriv ?_
  norm_num <;> ring

theorem checkpoint39rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin (4*t)))
      (4*cos (4*x)) x := by
  refine (mulD (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)).sin.congr_deriv ?_
  norm_num <;> ring

theorem checkpoint39accel (x : ℝ) :
    HasDerivAt (fun t : ℝ => (4*(cos (4*t))))
      (-16*sin (4*x)) x := by
  refine (mulD (hasDerivAt_const x (4 : ℝ)) (mulD (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)).cos).congr_deriv ?_
  norm_num <;> ring

theorem example58 (x : ℝ) (hd : 3*x+2 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t/((3*t)+2))^5))
      (10*x^4/(3*x+2)^6) x := by
  refine (powerChain (divD (hasDerivAt_id' x) (addD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) hd) 5).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem example59 (x : ℝ) (hc : cos (4*x^2-3*x+1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (tan (((4*(t^2))-(3*t))+1)))
      (secant (4*x^2-3*x+1)^2*(8*x-3)) x := by
  refine (tanD (addD (subD (mulD (hasDerivAt_const x (4 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) hc).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem checkpoint41 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (cos (t^3)))
      (-3*x^2*sin (x^3)) x := by
  refine (powerChain (hasDerivAt_id' x) 3).cos.congr_deriv ?_
  norm_num <;> ring

theorem example50 : tangent (fun x : ℝ => 1/(3*x-5)^2) 2 1 (-6) :=
  ⟨by norm_num, (example50slope 2 (by norm_num)).congr_deriv (by norm_num)⟩

theorem checkpoint35 : tangent (fun x : ℝ => (x^2-2)^3) (-2) 8 (-48) :=
  ⟨by norm_num, (checkpoint35slope (-2)).congr_deriv (by norm_num)⟩

theorem example51 (g : ℝ → ℝ) (x v : ℝ) (h : HasDerivAt g v x) :
    HasDerivAt (fun t => cos (g t)) (-sin (g x)*v) x := h.cos

theorem example56 : HasDerivAt (fun t => sin (2*t)+cos (3*t)) (-2) (π/6) := by
  refine (example56rate _).congr_deriv ?_
  rw [show 2*(π/6) = π/3 by ring, show 3*(π/6) = π/2 by ring,
    cos_pi_div_three, sin_pi_div_two]
  norm_num

theorem checkpoint39 (t : ℝ) :
    HasDerivAt (deriv (fun u => sin (4*u))) (-16*sin (4*t)) t :=
  nextDerivative (Filter.Eventually.of_forall checkpoint39rate) (checkpoint39accel t)

theorem example57 (f g : ℝ → ℝ) (value : g 1 = 4) (inner : HasDerivAt g 3 1)
    (outer : HasDerivAt f 7 4) : HasDerivAt (fun t => f (g t)) 21 1 := by
  rw [← value] at outer
  exact (chainRule outer inner).congr_deriv (by norm_num)

theorem checkpoint40 (f g : ℝ → ℝ) (value : g 2 = -3) (inner : HasDerivAt g 4 2)
    (outer : HasDerivAt f 7 (-3)) : HasDerivAt (fun t => f (g t)) 28 2 := by
  rw [← value] at outer
  exact (chainRule outer inner).congr_deriv (by norm_num)

/-! ### Exercises 214–237. Each proof exhibits the inner derivative
and applies the corresponding outer rule. Root arguments are required
to be positive and denominators to be nonzero. -/

theorem exercise214 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((3*(2*(t^2)))-6))
      (12*x) x := by
  refine (subD (mulD (hasDerivAt_const x (3 : ℝ)) (mulD (hasDerivAt_const x (2 : ℝ)) (powerChain (hasDerivAt_id' x) 2))) (hasDerivAt_const x (6 : ℝ))).congr_deriv ?_
  norm_num <;> ring

theorem exercise215 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (6*(((7*t)-4)^3)))
      (126*(7*x-4)^2) x := by
  refine (mulD (hasDerivAt_const x (6 : ℝ)) (powerChain (subD (mulD (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (4 : ℝ))) 3)).congr_deriv ?_
  norm_num <;> ring

theorem exercise216 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin ((5*t)-1)))
      (5*cos (5*x-1)) x := by
  refine (subD (mulD (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))).sin.congr_deriv ?_
  norm_num <;> ring

theorem exercise217 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (cos (t/(-8))))
      (sin (x/(-8))/8) x := by
  refine (divD (hasDerivAt_id' x) (hasDerivAt_const x (-8 : ℝ)) (by norm_num)).cos.congr_deriv ?_
  norm_num <;> ring_nf

theorem exercise218 (x : ℝ) (hc : cos (9*x+2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (tan ((9*t)+2)))
      (9*secant (9*x+2)^2) x := by
  refine (tanD (addD (mulD (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) hc).congr_deriv ?_
  norm_num <;> ring

theorem exercise219 (x : ℝ) (hp : 0 < 4*(x^2-6*x)+3) :
    HasDerivAt (fun t : ℝ => (Real.sqrt ((4*((t^2)-(6*t)))+3)))
      (4*(2*x-6)/(2*√(4*(x^2-6*x)+3))) x := by
  refine ((addD (mulD (hasDerivAt_const x (4 : ℝ)) (subD (powerChain (hasDerivAt_id' x) 2) (mulD (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x)))) (hasDerivAt_const x (3 : ℝ))).sqrt hp.ne').congr_deriv ?_
  norm_num <;> ring

/-! ### Function decompositions for exercises 220–227

In each equality the function to the right of ∘ is the inner
substitution u. The derivative certificates use precisely these factors.
-/

theorem exercise220parts :
    (fun x : ℝ => (3*x-2)^6) = (fun u : ℝ => u^6) ∘ (fun x => 3*x-2) := rfl

theorem exercise221parts :
    (fun x : ℝ => (3*x^2+1)^3) = (fun u : ℝ => u^3) ∘ (fun x => 3*x^2+1) := rfl

theorem exercise222parts :
    (fun x => sin x^5) = (fun u : ℝ => u^5) ∘ sin := rfl

theorem exercise223parts :
    (fun x : ℝ => (x/7+7/x)^7) = (fun u : ℝ => u^7) ∘ (fun x => x/7+7/x) := rfl

theorem exercise224parts :
    (fun x => tan (secant x)) = tan ∘ secant := rfl

theorem exercise225parts :
    (fun x => cosecant (π*x+1)) = cosecant ∘ (fun x => π*x+1) := rfl

theorem exercise226parts :
    (fun x => cotangent x^2) = (fun u : ℝ => u^2) ∘ cotangent := rfl

theorem exercise227parts :
    (fun x => -6/sin x^3) = (fun u : ℝ => -6/u^3) ∘ sin := rfl

theorem exercise220 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((3*t)-2)^6))
      (18*(3*x-2)^5) x := by
  refine (powerChain (subD (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) 6).congr_deriv ?_
  norm_num <;> ring

theorem exercise221 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((3*(t^2))+1)^3))
      (18*x*(3*x^2+1)^2) x := by
  refine (powerChain (addD (mulD (hasDerivAt_const x (3 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (hasDerivAt_const x (1 : ℝ))) 3).congr_deriv ?_
  norm_num <;> ring

theorem exercise222 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((sin t)^5))
      (5*sin x^4*cos x) x := by
  refine (powerChain (hasDerivAt_id' x).sin 5).congr_deriv ?_
  norm_num <;> ring

theorem exercise223 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t/7)+(7/t))^7))
      (7*(x/7+7/x)^6*(1/7-7/x^2)) x := by
  refine (powerChain (addD (divD (hasDerivAt_id' x) (hasDerivAt_const x (7 : ℝ)) (by norm_num)) (divD (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x) hx)) 7).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise224 (x : ℝ) (hc : cos x ≠ 0) (ho : cos (secant x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (tan (secant t)))
      (secant (secant x)^2*secant x*tan x) x := by
  refine (tanD (secD (hasDerivAt_id' x) hc) ho).congr_deriv ?_
  norm_num <;> ring

theorem exercise225 (x : ℝ) (hs : sin (π*x+1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (cosecant ((π*t)+1)))
      (-π*cosecant (π*x+1)*cotangent (π*x+1)) x := by
  refine (cscD (addD (mulD (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) hs).congr_deriv ?_
  norm_num <;> ring

theorem exercise226 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((cotangent t)^2))
      (-2*cotangent x*cosecant x^2) x := by
  refine (powerChain (cotD (hasDerivAt_id' x) hs) 2).congr_deriv ?_
  norm_num <;> ring

theorem exercise227 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-6)/((sin t)^3)))
      (18*cos x/sin x^4) x := by
  refine (divD (hasDerivAt_const x (-6 : ℝ)) (powerChain (hasDerivAt_id' x).sin 3) (pow_ne_zero 3 hs)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise228 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((3*(t^2))+(3*t))-1)^4))
      (4*(3*x^2+3*x-1)^3*(6*x+3)) x := by
  refine (powerChain (subD (addD (mulD (hasDerivAt_const x (3 : ℝ)) (powerChain (hasDerivAt_id' x) 2)) (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) 4).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise229 (x : ℝ) (hd : 5-2*x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1/((5-(2*t))^2)))
      (4/(5-2*x)^3) x := by
  refine (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (subD (hasDerivAt_const x (5 : ℝ)) (mulD (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) 2) (pow_ne_zero 2 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise230 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((cos (π*t))^3))
      (-3*π*cos (π*x)^2*sin (π*x)) x := by
  refine (powerChain (mulD (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos 3).congr_deriv ?_
  norm_num <;> ring

theorem exercise231 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((((2*(t^3))-(t^2))+(6*t))+1)^3))
      (3*(2*x^3-x^2+6*x+1)^2*(6*x^2-2*x+6)) x := by
  refine (powerChain (addD (addD (subD (mulD (hasDerivAt_const x (2 : ℝ)) (powerChain (hasDerivAt_id' x) 3)) (powerChain (hasDerivAt_id' x) 2)) (mulD (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) 3).congr_deriv ?_
  norm_num <;> ring_nf <;> simp

theorem exercise232 (x : ℝ) (hs : sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1/((sin t)^2)))
      (-2*cos x/sin x^3) x := by
  refine (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (hasDerivAt_id' x).sin 2) (pow_ne_zero 2 hs)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise233 (x : ℝ) (hc : cos x ≠ 0) (hd : tan x+sin x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1/(((tan t)+(sin t))^3)))
      (-3*(secant x^2+cos x)/(tan x+sin x)^4) x := by
  refine (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (addD (tanD (hasDerivAt_id' x) hc) (hasDerivAt_id' x).sin) 3) (pow_ne_zero 3 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise234 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t^2)*((cos t)^4)))
      (2*x*cos x^4-4*x^2*cos x^3*sin x) x := by
  refine (mulD (powerChain (hasDerivAt_id' x) 2) (powerChain (hasDerivAt_id' x).cos 4)).congr_deriv ?_
  norm_num <;> ring

theorem exercise235 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin (cos (7*t))))
      (-7*cos (cos (7*x))*sin (7*x)) x := by
  refine (mulD (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x)).cos.sin.congr_deriv ?_
  norm_num <;> ring

theorem exercise236 (x : ℝ) (hc : cos (π*x^2) ≠ 0) (hp : 0 < 6+secant (π*x^2)) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (6+(secant (π*(t^2))))))
      (π*x*secant (π*x^2)*tan (π*x^2)/√(6+secant (π*x^2))) x := by
  refine ((addD (hasDerivAt_const x (6 : ℝ)) (secD (mulD (hasDerivAt_const x (π : ℝ)) (powerChain (hasDerivAt_id' x) 2)) hc)).sqrt hp.ne').congr_deriv ?_
  norm_num <;> ring

theorem exercise237 (x : ℝ) (hs : sin (4*x+1) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((cotangent ((4*t)+1))^3))
      (-12*cotangent (4*x+1)^2*cosecant (4*x+1)^2) x := by
  refine (powerChain (cotD (addD (mulD (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) hs) 3).congr_deriv ?_
  norm_num <;> ring

/-! ### Recovering inputs and derivatives from observed rates -/

/-- Both signs must be retained for the square root. -/
theorem exercise238 (f : ℝ → ℝ) (h : HasDerivAt f 4 1)
    (rate : HasDerivAt (fun t => f t^3) 10 1) :
    f 1 = √(5/6) ∨ f 1 = -√(5/6) := by
  have eq := (powerChain h 3).unique rate
  norm_num at eq
  have sq : (√(5/6))^2 = 5/6 := Real.sq_sqrt (by norm_num)
  have z : (f 1-√(5/6))*(f 1+√(5/6)) = 0 := by linarith
  rcases mul_eq_zero.mp z with a|a
  · exact Or.inl (sub_eq_zero.mp a)
  · exact Or.inr (by linarith)

theorem exercise239 (f : ℝ → ℝ) (d : ℝ) (given : f (-1) = -4)
    (hf : HasDerivAt f d (-1))
    (rate : HasDerivAt (fun t => (f t+5*t^2)^4) 3 (-1)) :
    d = 43/4 := by
  have quad := (powerChain (hasDerivAt_id' (-1 : ℝ)) 2).const_mul 5
  have eq := (powerChain (addD hf quad) 4).unique rate
  norm_num [given] at eq
  linarith

theorem exercise240 (f : ℝ → ℝ) (d : ℝ) (given : f 4 = 6)
    (hf : HasDerivAt f d 4)
    (rate : HasDerivAt (fun t => (f (t^3-2*t)+3*t)^2) 18 2) :
    d = -9/40 := by
  have inner : HasDerivAt (fun t : ℝ => t^3-2*t) 10 2 := by
    refine (subD (powerChain (hasDerivAt_id' (2 : ℝ)) 3)
      ((hasDerivAt_id' (2 : ℝ)).const_mul 2)).congr_deriv ?_
    norm_num
  have h : HasDerivAt f d ((2 : ℝ)^3-2*2) := by norm_num; exact hf
  have eq := (powerChain (addD (chainRule (g := fun t => t^3-2*t) (x := 2) h inner)
    ((hasDerivAt_id' (2 : ℝ)).const_mul 3)) 2).unique rate
  norm_num [given] at eq
  linarith

theorem exercise241 : tangent (fun x => -sin (x/2)) 0 0 (-1/2) := by
  refine ⟨by simp, ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.neg.congr_deriv ?_⟩
  norm_num

theorem exercise242 : tangent (fun x : ℝ => (3*x+1/x)^2) 1 16 16 := by
  have h := hasDerivAt_id' (1 : ℝ)
  refine ⟨by norm_num, (powerChain (addD (h.const_mul 3)
    (divD (hasDerivAt_const (1 : ℝ) (1 : ℝ)) h one_ne_zero)) 2).congr_deriv ?_⟩
  norm_num

theorem exercise243 (x : ℝ) (hx : x ≠ 0) :
    deriv (fun t : ℝ => (t-6/t)^8) x = 0 ↔ x = √6 ∨ x = -√6 := by
  have h : HasDerivAt (fun t : ℝ => (t-6/t)^8)
      (8*(x-6/x)^7*(1+6/x^2)) x := by
    refine (powerChain (subD (hasDerivAt_id' x)
      (divD (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x) hx)) 8).congr_deriv ?_
    norm_num <;> ring_nf <;> simp
  have pos : 0 < 1+6/x^2 := by positivity
  have sq : (√6)^2 = 6 := Real.sq_sqrt (by norm_num)
  rw [h.deriv]
  constructor
  · intro hz
    have z := (mul_eq_zero.mp hz).resolve_right pos.ne'
    have w := (mul_eq_zero.mp z).resolve_left (by norm_num)
    have eq : x-6/x = 0 := by
      by_contra hn
      exact pow_ne_zero 7 hn w
    have v := (eq_div_iff hx).mp (sub_eq_zero.mp eq)
    have product : (x-√6)*(x+√6) = 0 := by linarith
    rcases mul_eq_zero.mp product with a|a
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro root
    have hz : x-6/x = 0 := by
      apply sub_eq_zero.mpr
      apply (eq_div_iff hx).mpr
      rcases root with a|a <;> rw [a] <;> linarith
    rw [hz]
    norm_num

/-- The normal has equation y = 1/2 - (x-1/4)/π. -/
theorem exercise244 :
    tangent (fun t => sin (π*t)^2) (1/4) (1/2) π ∧
    π*(-1/π) = -1 ∧ (1/2-((1/4 : ℝ)-1/4)/π) = 1/2 := by
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.pi_ne_zero
  have phase : π*(1/4) = π/4 := by ring
  refine ⟨⟨?_, ?_⟩, by field_simp, by ring⟩
  · change sin (π*(1/4))^2 = 1/2
    rw [phase, sin_pi_div_four, div_pow, sq]
    norm_num
  · refine (powerChain ((hasDerivAt_id' (1/4 : ℝ)).const_mul π).sin 2).congr_deriv ?_
    rw [phase, sin_pi_div_four, cos_pi_div_four]
    norm_num <;> linarith [congrArg (fun z : ℝ => z*π) sq]

/-! Each table exercise takes just the cells it uses, so its dependencies
can be checked against the four rows on PDF p. 86. -/

theorem exercise245 (f g : ℝ → ℝ) (g₀ : g 0 = 0) (dg : HasDerivAt g 2 0)
    (df : HasDerivAt f 5 0) : HasDerivAt (fun t => f (g t)) 10 0 := by
  have h : HasDerivAt f 5 (g 0) := by rw [g₀]; exact df
  exact (chainRule h dg).congr_deriv (by norm_num)

theorem exercise246 (f g : ℝ → ℝ) (f₀ : f 0 = 2) (df : HasDerivAt f 5 0)
    (dg : HasDerivAt g (-1) 2) : HasDerivAt (fun t => g (f t)) (-5) 0 := by
  have h : HasDerivAt g (-1) (f 0) := by rw [f₀]; exact dg
  exact (chainRule h df).congr_deriv (by norm_num)

theorem exercise247 (g : ℝ → ℝ) (g₁ : g 1 = 3) (dg : HasDerivAt g 0 1) :
    HasDerivAt (fun t => 1/(t^4+g t)^2) (-1/8) 1 := by
  have h := addD (powerChain (hasDerivAt_id' (1 : ℝ)) 4) dg
  refine (divD (hasDerivAt_const (1 : ℝ) (1 : ℝ)) (powerChain h 2)
    (by norm_num [g₁])).congr_deriv ?_
  norm_num [g₁]

theorem exercise248 (f g : ℝ → ℝ) (f₃ : f 3 = 3) (g₃ : g 3 = 2)
    (df : HasDerivAt f (-3) 3) (dg : HasDerivAt g 3 3) :
    HasDerivAt (fun t => (f t/g t)^2) (-45/4) 3 := by
  refine (powerChain (divD df dg (by norm_num [g₃])) 2).congr_deriv ?_
  norm_num [f₃, g₃]

theorem exercise249 (f : ℝ → ℝ) (f₁ : f 1 = 1) (d₁ : HasDerivAt f (-2) 1)
    (d₂ : HasDerivAt f 4 2) : HasDerivAt (fun t => f (t+f t)) (-4) 1 := by
  have h : HasDerivAt f 4 (1+f 1) := by rw [f₁]; norm_num <;> exact d₂
  exact (chainRule (g := fun t => t+f t) (x := 1) h (addD (hasDerivAt_id' _) d₁)).congr_deriv (by norm_num)

theorem exercise250 (g : ℝ → ℝ) (g₂ : g 2 = 1) (dg : HasDerivAt g (-1) 2) :
    HasDerivAt (fun t => (1+g t)^3) (-12) 2 := by
  refine (powerChain (dg.const_add 1) 3).congr_deriv ?_
  norm_num [g₂]

theorem exercise251 (f g : ℝ → ℝ) (f₁ : f 1 = 1) (df : HasDerivAt f (-2) 1)
    (dg : HasDerivAt g 3 3) :
    HasDerivAt (fun t => g (2+f (t^2))) (-12) 1 := by
  have h : HasDerivAt f (-2) ((1 : ℝ)^2) := by rw [one_pow]; exact df
  have k : HasDerivAt g 3 (2+f (1^2)) := by norm_num [f₁] <;> exact dg
  have inner := chainRule h (powerChain (hasDerivAt_id' (1 : ℝ)) 2)
  exact (chainRule (g := fun t => 2+f (t^2)) (x := 1) k (inner.const_add 2)).congr_deriv (by norm_num)

theorem exercise252 (f g : ℝ → ℝ) (g₀ : g 0 = 0) (df : HasDerivAt f 5 0)
    (dg : HasDerivAt g 2 0) : HasDerivAt (fun t => f (g (sin t))) 10 0 := by
  have h : HasDerivAt g 2 (sin 0) := by rw [sin_zero]; exact dg
  have k : HasDerivAt f 5 (g (sin 0)) := by rw [sin_zero, g₀]; exact df
  exact (tripleChain k h (Real.hasDerivAt_sin _)).congr_deriv (by norm_num)

/-! ### Rates of change in mechanics and applied models -/

theorem exercise253velocity (x : ℝ) (hd : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => (100/((t+1)^2)))
      (-200/(x+1)^3) x := by
  refine (divD (hasDerivAt_const x (100 : ℝ)) (powerChain (addD (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 2) (pow_ne_zero 2 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise253acceleration (x : ℝ) (hd : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-200)/((t+1)^3)))
      (600/(x+1)^4) x := by
  refine (divD (hasDerivAt_const x (-200 : ℝ)) (powerChain (addD (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 3) (pow_ne_zero 3 hd)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise254velocity (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((-3)*(cos ((π*t)+(π/4)))))
      (3*π*sin (π*x+π/4)) x := by
  refine (mulD (hasDerivAt_const x (-3 : ℝ)) (addD (mulD (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x ((π/4) : ℝ))).cos).congr_deriv ?_
  norm_num <;> ring

theorem exercise255marginal (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((0.0001*(t^3))-(0.02*(t^2)))+(3*t))+300))
      (0.0003*x^2-0.04*x+3) x := by
  refine (addD (addD (subD (mulD (hasDerivAt_const x (0.0001 : ℝ)) (powerChain (hasDerivAt_id' x) 3)) (mulD (hasDerivAt_const x (0.02 : ℝ)) (powerChain (hasDerivAt_id' x) 2))) (mulD (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (300 : ℝ))).congr_deriv ?_
  norm_num <;> ring

theorem exercise256 (x : ℝ) (hd : x+7 ≠ 0) :
    HasDerivAt (fun t : ℝ => (π*((2-(100/((t+7)^2)))^2)))
      (400*π*(2-100/(x+7)^2)/(x+7)^3) x := by
  refine (mulD (hasDerivAt_const x (π : ℝ)) (powerChain (subD (hasDerivAt_const x (2 : ℝ)) (divD (hasDerivAt_const x (100 : ℝ)) (powerChain (addD (hasDerivAt_id' x) (hasDerivAt_const x (7 : ℝ))) 2) (pow_ne_zero 2 hd))) 2)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise257 (x : ℝ) (hd : x+1 ≠ 0) :
    HasDerivAt (fun t : ℝ => (((4/3)*π)*(((1/((t+1)^2))-(1/12))^3)))
      (-8*π*(1/(x+1)^2-1/12)^2/(x+1)^3) x := by
  refine (mulD (mulD (hasDerivAt_const x ((4/3) : ℝ)) (hasDerivAt_const x (π : ℝ))) (powerChain (subD (divD (hasDerivAt_const x (1 : ℝ)) (powerChain (addD (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 2) (pow_ne_zero 2 hd)) (hasDerivAt_const x ((1/12) : ℝ))) 3)).congr_deriv ?_
  norm_num <;> field_simp <;> ring

theorem exercise258rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (94-(10*(cos ((π/12)*(t-2))))))
      ((5*π/6)*sin (π/12*(x-2))) x := by
  refine (subD (hasDerivAt_const x (94 : ℝ)) (mulD (hasDerivAt_const x (10 : ℝ)) (mulD (hasDerivAt_const x ((π/12) : ℝ)) (subD (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).cos)).congr_deriv ?_
  norm_num <;> ring

theorem exercise259rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((5*(sin (((π/6)*t)-(7*π/6))))+8))
      ((5*π/6)*cos (π/6*x-7*π/6)) x := by
  refine (addD (mulD (hasDerivAt_const x (5 : ℝ)) (subD (mulD (hasDerivAt_const x ((π/6) : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x ((7*π/6) : ℝ))).sin) (hasDerivAt_const x (8 : ℝ))).congr_deriv ?_
  norm_num <;> ring

/-- Velocity in m/s and acceleration in m/s². Their opposite signs
give a negative derivative of speed at six seconds. -/
theorem exercise253 :
    let s := fun t : ℝ => 100/(t+1)^2
    HasDerivAt s (-200/343) 6 ∧ HasDerivAt (deriv s) (600/2401) 6 ∧
    (-200/343 : ℝ)*(600/2401) < 0 := by
  intro s
  refine ⟨(exercise253velocity 6 (by norm_num)).congr_deriv (by norm_num), ?_, by norm_num⟩
  have accel := exercise253acceleration 6 (by norm_num)
  refine nextDerivative ?_ (accel.congr_deriv (by norm_num))
  filter_upwards [nearNonzero (f := fun t : ℝ => t+1) (x := 6)
    (by fun_prop) (by norm_num)] with t ht
  exact exercise253velocity t ht

/-- Position in inches and velocity in inches per second. -/
theorem exercise254 :
    let s := fun t : ℝ => -3*cos (π*t+π/4)
    s 1.5 = -3*√2/2 ∧ HasDerivAt s (-3*π*√2/2) 1.5 := by
  intro s
  have phase : π*1.5+π/4 = 2*π-π/4 := by ring
  constructor
  · unfold s
    rw [phase, cos_two_pi_sub, cos_pi_div_four]
    ring
  · refine (exercise254velocity _).congr_deriv ?_
    rw [phase, sin_two_pi_sub, sin_pi_div_four]
    ring

def productionCost (x : ℝ) := 0.0001*x^3-0.02*x^2+3*x+300

theorem exercise255 (t : ℝ) :
    HasDerivAt (fun u => productionCost (1600+100*u))
      ((0.0003*(1600+100*t)^2-0.04*(1600+100*t)+3)*100) t := by
  have h : HasDerivAt (fun u : ℝ => 1600+100*u) 100 t := by
    refine (((hasDerivAt_id' t).const_mul 100).const_add 1600).congr_deriv ?_
    norm_num
  exact chainRule (exercise255marginal (1600+100*t)) h

/-- Dollars per week at the end of week two. -/
theorem exercise255value :
    HasDerivAt (fun u => productionCost (1600+100*u)) 90300 2 :=
  (exercise255 2).congr_deriv (by norm_num)

/-- Square inches per second at four seconds. -/
theorem exercise256value :
    HasDerivAt (fun t : ℝ => π*(2-100/(t+7)^2)^2) (56800*π/161051) 4 :=
  (exercise256 4 (by norm_num)).congr_deriv (by ring)

/-- Volume rate in cubic feet per minute. A negative rate means melting. -/
theorem exercise257value :
    HasDerivAt (fun t : ℝ => (4/3)*π*(1/(t+1)^2-1/12)^3) (-π/36) 1 :=
  (exercise257 1 (by norm_num)).congr_deriv (by ring)

/-- Degrees Fahrenheit per hour at 4 p.m. -/
theorem exercise258 :
    HasDerivAt (fun t => 94-10*cos (π/12*(t-2))) (-5*π/12) 16 := by
  refine (exercise258rate _).congr_deriv ?_
  rw [show π/12*(16-2) = π/6+π by ring, sin_add_pi, sin_pi_div_six]
  ring

/-- Depth change in feet per hour at 6 a.m. -/
theorem exercise259 :
    HasDerivAt (fun t => 5*sin (π/6*t-7*π/6)+8) (5*π*√3/12) 6 := by
  refine (exercise259rate _).congr_deriv ?_
  rw [show π/6*6-7*π/6 = -(π/6) by ring, cos_neg, cos_pi_div_six]
  ring

/-! ### Graph data for the diving board and the tangent checks -/

/-- The coordinates are position, velocity and acceleration at time t. -/
def boardState (t : ℝ) : ℝ × ℝ × ℝ := (-5*cos t, 5*sin t, 5*cos t)

theorem exercise202samples :
    boardState 0 = (-5,0,5) ∧ boardState (π/2) = (0,5,0) ∧
    boardState π = (5,0,-5) ∧ boardState (3*π/2) = (0,-5,0) ∧
    boardState (2*π) = (-5,0,5) := by
  rw [show 3*π/2 = π/2+π by ring]
  norm_num [boardState, sin_add_pi, cos_add_pi]

theorem exercise202bounds (t : ℝ) :
    |-5*cos t| ≤ 5 ∧ |5*sin t| ≤ 5 ∧ |5*cos t| ≤ 5 := by
  have hc := abs_le.mp (Real.abs_cos_le_one t)
  have hs := abs_le.mp (Real.abs_sin_le_one t)
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

/-- All three traces repeat with the same least positive period. -/
theorem exercise202period (T : ℝ) (positive : 0 < T)
    (periodic : Function.Periodic boardState T) : 2*π ≤ T := by
  have h := congrArg Prod.fst (periodic 0)
  change -5*cos (0+T) = -5*cos 0 at h
  rw [zero_add, cos_zero] at h
  have one : cos T = 1 := by linarith
  by_contra! hsmall
  have hp := Real.pi_pos
  exact positive.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hsmall).mp one)

/-- A tangent matches both the plotted value and the limiting secant
slope. The vertical error divided by horizontal distance tends to zero. -/
theorem tangentError {f : ℝ → ℝ} {a b m : ℝ} (ht : tangent f a b m) :
    Tendsto (fun u => (f (a+u)-(b+m*u))/u) (𝓝[≠] 0) (𝓝 0) := by
  have lim := hasDerivAt_iff_tendsto_slope_zero.mp ht.2
  have c : Tendsto (fun _ : ℝ => m) (𝓝[≠] 0) (𝓝 m) := tendsto_const_nhds
  have d := lim.sub c
  rw [sub_self] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u ≠ 0 at hu
  simp only [smul_eq_mul, ht.1]
  field_simp
  <;> ring

end PhysicsDegree.Derivatives.Chain
end
