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
namespace PhysicsDegree.Derivatives.Rules

/-! ## Calculus Volume 1, §§3.3–3.4, chapter PDF pp. 35–64

Every differentiation claim is a real two-sided derivative unless a
one-sided set is specified. Formulas modeling time or physical quantities
use their natural domains in the applications.
-/

/-- Theorem 3.2, constant rule. -/
theorem law2 (c x : ℝ) : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c

/-- Theorem 3.3, natural powers. This also covers zero by natural subtraction. -/
theorem law3 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^n) ((n : ℝ)*x^(n-1)) x := by
  exact hasDerivAt_pow n x

section Rules
variable {f g : ℝ → ℝ} {a p q : ℝ}

theorem dadd (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u+g u) (p+q) a := hf.add hg

theorem dsub (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u-g u) (p-q) a := hf.sub hg

theorem dmul (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u*g u) (p*g a+f a*q) a := hf.mul hg

theorem ddiv (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) (h : g a ≠ 0) :
    HasDerivAt (fun u => f u/g u) ((p*g a-f a*q)/g a^2) a := hf.div hg h

theorem dpow (hf : HasDerivAt f p a) (n : ℕ) :
    HasDerivAt (fun u => f u^n) ((n : ℝ)*f a^(n-1)*p) a := hf.pow n

/-- Theorem 3.4. Linearity. -/
theorem law4 (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) (c : ℝ) :
    HasDerivAt (fun u => f u+g u) (p+q) a ∧
    HasDerivAt (fun u => f u-g u) (p-q) a ∧
    HasDerivAt (fun u => c*f u) (c*p) a := ⟨dadd hf hg,dsub hf hg,hf.const_mul c⟩

theorem law5 (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u*g u) (p*g a+q*f a) a :=
  (dmul hf hg).congr_deriv (by ring)

theorem law6 (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) (h : g a ≠ 0) :
    HasDerivAt (fun u => f u/g u) ((p*g a-q*f a)/g a^2) a :=
  (ddiv hf hg h).congr_deriv (by ring)

end Rules

/-- Theorem 3.7 includes all negative integer powers off the origin. -/
theorem law7 (k : ℤ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u^k) ((k : ℝ)*x^(k-1)) x :=
  hasDerivAt_zpow k x (Or.inl hx)

/-- Graph of a tangent in slope-intercept form, with incidence at the base point. -/
def Tangent (f : ℝ → ℝ) (a m b : ℝ) : Prop :=
  HasDerivAt f m a ∧ f a = m*a+b

theorem tangentPointSlope {f : ℝ → ℝ} {a m b : ℝ} (h : Tangent f a m b) (x y : ℝ) :
    y = m*x+b ↔ y-f a = m*(x-a) := by
  rw [h.2]
  constructor <;> intro k <;> linarith

theorem example17 (x : ℝ) : HasDerivAt (fun _ : ℝ => (8 : ℝ)) 0 x := law2 8 x
theorem checkpoint11 (x : ℝ) : HasDerivAt (fun _ : ℝ => (-3 : ℝ)) 0 x := law2 (-3) x

theorem example18 (x : ℝ) : HasDerivAt (fun u : ℝ => u^3) (3*x^2) x := by
  exact (law3 3 x).congr_deriv (by norm_num)

theorem checkpoint12 (x : ℝ) : HasDerivAt (fun u : ℝ => u^4) (4*x^3) x := by
  exact (law3 4 x).congr_deriv (by norm_num)

theorem example19 (x : ℝ) : HasDerivAt (fun u : ℝ => u^10) (10*x^9) x := by
  exact (law3 10 x).congr_deriv (by norm_num)

theorem checkpoint13 (x : ℝ) : HasDerivAt (fun u : ℝ => u^7) (7*x^6) x := by
  exact (law3 7 x).congr_deriv (by norm_num)

theorem example20 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) x ∧
    HasDerivAt (fun u : ℝ => 3*u^2) (6*x) x := by
  have h : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by exact (law3 2 x).congr_deriv (by norm_num)
  exact ⟨h, (h.const_mul 3).congr_deriv (by ring)⟩


theorem example21 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5+7) (10*x^4) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (7 : ℝ))).congr_deriv
  norm_num <;> ring

theorem checkpoint14 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3-6*u^2+3) (6*x^2-12*x) (x) := by
  apply (dadd (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_const x (3 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example22 : Tangent (fun u : ℝ => u^2-4*u+6) (1) (-2) (5) := by
  constructor
  · apply (dadd (dsub (dpow (hasDerivAt_id' (1 : ℝ)) 2) (dmul (hasDerivAt_const (1 : ℝ) (4 : ℝ)) (hasDerivAt_id' (1 : ℝ)))) (hasDerivAt_const (1 : ℝ) (6 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem checkpoint15 : Tangent (fun u : ℝ => 3*u^2-11) (2) (12) (-23) := by
  constructor
  · apply (dsub (dmul (hasDerivAt_const (2 : ℝ) (3 : ℝ)) (dpow (hasDerivAt_id' (2 : ℝ)) 2)) (hasDerivAt_const (2 : ℝ) (11 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem example23 (f g : ℝ → ℝ) (hf : HasDerivAt f (-4) 2) (hg : HasDerivAt g 6 2)
    (a : f 2 = 3) (b : g 2 = 1) : HasDerivAt (fun x => f x*g x) 14 2 := by
  apply (dmul hf hg).congr_deriv
  norm_num [a,b]

theorem example24 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u^2+2)*(3*u^3-5*u)) (15*x^4+3*x^2-10) (x) := by
  apply (dmul (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ))) (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring

theorem example24Check (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^5+u^3-10*u) (15*x^4+3*x^2-10) (x) := by
  apply (dsub (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (10 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem checkpoint16 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5*(4*u^2+u)) (56*x^6+12*x^5) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (dadd (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example25 (x : ℝ) (h : 4*x+3 ≠ 0) :
    HasDerivAt (fun u : ℝ => 5*u^2/(4*u+3)) ((20*x^2+30*x)/(4*x+3)^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dadd (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (3 : ℝ))) (by exact h)).congr_deriv
  norm_num <;> ring

theorem checkpoint17 (x : ℝ) (h : 4*x-3 ≠ 0) :
    HasDerivAt (fun u : ℝ => (3*u+1)/(4*u-3)) (-13/(4*x-3)^2) (x) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (3 : ℝ))) (by exact h)).congr_deriv
  norm_num <;> ring

theorem example26 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u^(-4 : ℤ)) (-4*x^(-5 : ℤ)) x := by
  apply (law7 (-4) x hx).congr_deriv
  norm_num

theorem example27 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => 6/u^2) (-12/x^3) (x) := by
  apply (ddiv (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem checkpoint18 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/u^7) (-7/x^8) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 7) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example28 (g h : ℝ → ℝ) (x p q : ℝ) (hg : HasDerivAt g p x) (hh : HasDerivAt h q x) :
    HasDerivAt (fun u : ℝ => 3*(h u)+u^2*(g u)) (3*q+2*x*g x+x^2*p) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (3 : ℝ)) hh) (dmul (dpow (hasDerivAt_id' x) 2) hg)).congr_deriv
  norm_num <;> ring

theorem example29 (f g h : ℝ → ℝ) (x p q r : ℝ) (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) (hh : HasDerivAt h r x) :
    HasDerivAt (fun u : ℝ => (f u)*(g u)*(h u)) (p*g x*h x+f x*q*h x+f x*g x*r) (x) := by
  apply (dmul (dmul hf hg) hh).congr_deriv
  norm_num <;> ring

theorem example30 (h : ℝ → ℝ) (x p : ℝ) (hh : HasDerivAt h p x) (hn : 3*x+2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 2*u^3*(h u)/(3*u+2)) ((12*x^3*h x+12*x^2*h x+6*x^4*p+4*x^3*p)/(3*x+2)^2) (x) := by
  apply (ddiv (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) hh) (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) (by exact hn)).congr_deriv
  norm_num <;> ring

theorem checkpoint19 (f g : ℝ → ℝ) (x p q : ℝ) (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) :
    HasDerivAt (fun u : ℝ => 3*(f u)-2*(g u)) (3*p-2*q) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (3 : ℝ)) hf) (dmul (hasDerivAt_const x (2 : ℝ)) hg)).congr_deriv
  norm_num <;> ring

theorem example31Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-7*u^2+8*u+1) ((3*x-2)*(x-4)) (x) := by
  apply (dadd (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (7 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example32 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u/(u^2+1)) ((1-x^2)/(x^2+1)^2) (x) := by
  apply (ddiv (hasDerivAt_id' x) (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (1 : ℝ))) (by positivity)).congr_deriv
  norm_num <;> ring

theorem checkpoint20Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^2-3*u+2) (8*x-3) (x) := by
  apply (dadd (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (2 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example31 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-7*u^2+8*u+1) 0 x ↔ x = 2/3 ∨ x = 4 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp ((example31Derivative x).unique h) with e | e
    · left; linarith
    · right; linarith
  · intro h; apply (example31Derivative x).congr_deriv
    rcases h with rfl | rfl <;> norm_num

theorem example32Initial : HasDerivAt (fun t : ℝ => t/(t^2+1)) 1 0 :=
  (example32 0).congr_deriv (by norm_num)

theorem checkpoint20 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^2-3*u+2) 2 x ↔ x = 5/8 := by
  constructor
  · intro h; linarith [(checkpoint20Derivative x).unique h]
  · intro h; apply (checkpoint20Derivative x).congr_deriv; linarith

/-! ### Student project, Formula One grandstands, PDF pp. 49–50

The test compares ideal tangent trajectories with the stated front
corner at y = 2.8. No real-world safety assessment is implied. -/

def track (x : ℝ) := x^3+3*x^2+x

theorem trackSlope (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3+3*u^2+u) (3*x^2+6*x+1) (x) := by
  apply (dadd (dadd (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem project1 (x : ℝ) (incoming : x < 0) :
    (HasDerivAt track 1 x ↔ x = -2) ∧ track (-2) = 2 := by
  refine ⟨?_, by norm_num [track]⟩
  constructor
  · intro h
    have e : x*(x+2) = 0 := by linarith [(trackSlope x).unique h]
    have k := (mul_eq_zero.mp e).resolve_left incoming.ne
    linarith
  · intro h; apply (trackSlope x).congr_deriv; rw [h]; norm_num

theorem project2 : Tangent track (-2) 1 4 :=
  ⟨(trackSlope (-2)).congr_deriv (by norm_num), by norm_num [track]⟩

theorem project3 (x : ℝ) (crossing : x+4 = 2.8) : x = -1.2 ∧ -1.9 < x :=
  ⟨by linarith, by linarith⟩

theorem project4 : Tangent track (-2.5) 4.75 12.5 ∧ track (-2.5) = 0.625 :=
  ⟨⟨(trackSlope (-2.5)).congr_deriv (by norm_num), by norm_num [track]⟩, by norm_num [track]⟩

theorem project5 (x : ℝ) (crossing : 4.75*x+12.5 = 2.8) :
    x = -194/95 ∧ -2.5 < x ∧ x < -1.9 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Under the horizontal clearance test, the earlier departure requires
relocating the front corner leftward beyond both crossings. -/
theorem project6 (corner : ℝ) :
    (corner < -1.2 ∧ corner < -194/95) ↔ corner < -194/95 := by
  exact ⟨fun h => h.2, fun h => ⟨by linarith,h⟩⟩

/-! ### Exercises 106–125. Derivatives and tangent graphs -/


theorem exercise106 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^7+10) (7*x^6) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 7) (hasDerivAt_const x (10 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise107 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u^3-u+1) (15*x^2-1) (x) := by
  apply (dadd (dsub (dmul (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise108 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^2-7*u) (8*x-7) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise109 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 8*u^4+9*u^2-1) (32*x^3+18*x) (x) := by
  apply (dsub (dadd (dmul (hasDerivAt_const x (8 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (dmul (hasDerivAt_const x (9 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise110 (x : ℝ) (hn : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u^4+2/u) (4*x^3-2/x^2) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 4) (ddiv (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x) (by positivity))).congr_deriv
  norm_num <;> ring

theorem exercise111 (x : ℝ) (hn : x+1 ≠ 0) :
    HasDerivAt (fun u : ℝ => 3*u*(18*u^4+13/(u+1))) (270*x^4+39/(x+1)^2) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (dadd (dmul (hasDerivAt_const x (18 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (ddiv (hasDerivAt_const x (13 : ℝ)) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) (by exact hn)))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise112 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u+2)*(2*u^2-3)) (6*x^2+8*x-3) (x) := by
  apply (dmul (dadd (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ))) (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise113 (x : ℝ) (hn : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u^2*(2/u^2+5/u^3)) (-5/x^2) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 2) (dadd (ddiv (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2) (by positivity)) (ddiv (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 3) (by positivity)))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise114 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u^3+2*u^2-4)/3) ((3*x^2+4*x)/3) (x) := by
  apply (ddiv (dsub (dadd (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_const x (4 : ℝ))) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise115 (x : ℝ) (hn : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (4*u^3-2*u+1)/u^2) (4+2/x^2-2/x^3) (x) := by
  apply (ddiv (dadd (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) (dpow (hasDerivAt_id' x) 2) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise116 (x : ℝ) (hn : x^2-4 ≠ 0) :
    HasDerivAt (fun u : ℝ => (u^2+4)/(u^2-4)) (-16*x/(x^2-4)^2) (x) := by
  apply (ddiv (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (4 : ℝ))) (dsub (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (4 : ℝ))) (by exact hn)).congr_deriv
  norm_num <;> ring

theorem exercise117 (x : ℝ) (hn : x^2-7*x+1 ≠ 0) :
    HasDerivAt (fun u : ℝ => (u+9)/(u^2-7*u+1)) ((-x^2-18*x+64)/(x^2-7*x+1)^2) (x) := by
  apply (ddiv (dadd (hasDerivAt_id' x) (hasDerivAt_const x (9 : ℝ))) (dadd (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))) (by exact hn)).congr_deriv
  norm_num <;> ring

theorem exercise118 : Tangent (fun u : ℝ => 3*u^2+4*u+1) (0) (4) (1) := by
  constructor
  · apply (dadd (dadd (dmul (hasDerivAt_const (0 : ℝ) (3 : ℝ)) (dpow (hasDerivAt_id' (0 : ℝ)) 2)) (dmul (hasDerivAt_const (0 : ℝ) (4 : ℝ)) (hasDerivAt_id' (0 : ℝ)))) (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem exercise119 : Tangent (fun u : ℝ => 2*Real.sqrt u+1) 4 (1/2) 3 := by
  have h : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · apply (((Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).const_mul 2).add_const 1).congr_deriv
    norm_num [h]
  · norm_num [h]

theorem exercise120 : Tangent (fun u : ℝ => 2*u/(u-1)) (-1) (-1/2) (1/2) := by
  constructor
  · apply (ddiv (dmul (hasDerivAt_const (-1 : ℝ) (2 : ℝ)) (hasDerivAt_id' (-1 : ℝ))) (dsub (hasDerivAt_id' (-1 : ℝ)) (hasDerivAt_const (-1 : ℝ) (1 : ℝ))) (by norm_num)).congr_deriv
    norm_num
  · norm_num

theorem exercise121 : Tangent (fun u : ℝ => 2/u-3/u^2) (1) (4) (-5) := by
  constructor
  · apply (dsub (ddiv (hasDerivAt_const (1 : ℝ) (2 : ℝ)) (hasDerivAt_id' (1 : ℝ)) (by norm_num)) (ddiv (hasDerivAt_const (1 : ℝ) (3 : ℝ)) (dpow (hasDerivAt_id' (1 : ℝ)) 2) (by norm_num))).congr_deriv
    norm_num
  · norm_num

theorem exercise122 (f g : ℝ → ℝ) (x p q : ℝ) (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) :
    HasDerivAt (fun u : ℝ => 4*(f u)+(g u)/7) (4*p+q/7) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (4 : ℝ)) hf) (ddiv hg (hasDerivAt_const x (7 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise123 (f : ℝ → ℝ) (x p : ℝ) (hf : HasDerivAt f p x) :
    HasDerivAt (fun u : ℝ => u^3*(f u)) (3*x^2*f x+x^3*p) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 3) hf).congr_deriv
  norm_num <;> ring

theorem exercise124 (f g : ℝ → ℝ) (x p q : ℝ) (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) :
    HasDerivAt (fun u : ℝ => (f u)*(g u)/2) ((p*g x+f x*q)/2) (x) := by
  apply (ddiv (dmul hf hg) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise125 (f g : ℝ → ℝ) (x p q : ℝ) (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) (hn : g x+2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 3*(f u)/((g u)+2)) (3*(p*(g x+2)-f x*q)/(g x+2)^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) hf) (dadd hg (hasDerivAt_const x (2 : ℝ))) (by exact hn)).congr_deriv
  norm_num <;> ring

/-! ### Exercises 126–132. Table values and graph corners -/

theorem exercise126 (f g : ℝ → ℝ) (hf : HasDerivAt f (-1) 1) (hg : HasDerivAt g 4 1)
    (h : f 1 = 3) : HasDerivAt (fun x => x*f x + 4*g x) 18 1 := by
  apply (dadd (dmul (hasDerivAt_id' 1) hf) (hg.const_mul 4)).congr_deriv
  norm_num [h]

theorem exercise127 (f g : ℝ → ℝ) (hf : HasDerivAt f 7 2) (hg : HasDerivAt g 1 2)
    (a : f 2 = 5) (b : g 2 = 3) : HasDerivAt (fun x => f x/g x) (16/9) 2 := by
  apply (ddiv hf hg (by rw [b]; norm_num)).congr_deriv
  norm_num [a,b]

theorem exercise128 (f g : ℝ → ℝ) (hf : HasDerivAt f 8 3) (hg : HasDerivAt g 2 3)
    (a : f 3 = -2) (b : g 3 = -4) : HasDerivAt (fun x => 2*x+f x*g x) (-34) 3 := by
  apply (dadd ((hasDerivAt_id' 3).const_mul 2) (dmul hf hg)).congr_deriv
  norm_num [a,b]

/-- At x = 4 the given table puts a zero in the denominator. The graph
of the original quotient has no point there, whatever the derivative values. -/
theorem exercise129 (f g : ℝ → ℝ) (a : f 4 = 0) (b : g 4 = 6) :
    ¬∃ y : ℝ, (y-1/4)*f 4 = g 4 := by
  simp [a,b]

/-- The solid V and the dashed saturation curve from PDF p. 52. -/
def graphF (x : ℝ) := if x ≤ 3 then 4-x else x-2
def graphG (x : ℝ) := if x ≤ 2.5 then x else 2.5

theorem graphFAtOne : HasDerivAt graphF (-1) 1 := by
  apply ((hasDerivAt_id' (1 : ℝ)).const_sub 4).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 3 by norm_num)] with x hx
  exact if_pos (le_of_lt (show x < 3 from hx))

theorem graphFAtFour : HasDerivAt graphF 1 4 := by
  apply ((hasDerivAt_id' (4 : ℝ)).sub_const 2).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with x hx
  exact if_neg (not_le.mpr (show 3 < x from hx))

theorem graphGAtOne : HasDerivAt graphG 1 1 := by
  apply (hasDerivAt_id' (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 2.5 by norm_num)] with x hx
  exact if_pos (le_of_lt (show x < 2.5 from hx))

theorem graphGFlat (a : ℝ) (ha : 2.5 < a) : HasDerivAt graphG 0 a := by
  apply (hasDerivAt_const a (2.5 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact if_neg (not_le.mpr (show 2.5 < x from hx))

/-- The slope on the left of the V is -1 and on the right it is 1. -/
theorem graphFCorner : ¬ DifferentiableAt ℝ graphF 3 := by
  intro h
  have ds := hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt
  have l : Tendsto (slope graphF 3) (𝓝[<] 3) (𝓝 (-1)) := by
    have side : ∀ᶠ x in 𝓝[<] (3 : ℝ), x < 3 := self_mem_nhdsWithin
    apply (show Tendsto (fun _ : ℝ => (-1 : ℝ)) (𝓝[<] 3) (𝓝 (-1)) from tendsto_const_nhds).congr'
    filter_upwards [side] with x hx
    simp only [slope_def_field, graphF, if_pos hx.le, if_pos le_rfl]
    symm
    apply (div_eq_iff (sub_ne_zero.mpr hx.ne)).2
    ring
  have r : Tendsto (slope graphF 3) (𝓝[>] 3) (𝓝 1) := by
    have side : ∀ᶠ x in 𝓝[>] (3 : ℝ), 3 < x := self_mem_nhdsWithin
    apply (show Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 3) (𝓝 1) from tendsto_const_nhds).congr'
    filter_upwards [side] with x hx
    simp only [slope_def_field, graphF, if_neg (not_le.mpr hx), if_pos le_rfl]
    symm
    apply (div_eq_iff (sub_ne_zero.mpr hx.ne')).2
    ring
  linarith [tendsto_nhds_unique l ds.1, tendsto_nhds_unique r ds.2]

theorem exercise130 :
    HasDerivAt (fun x => graphF x+graphG x) 0 1 ∧
    ¬ DifferentiableAt ℝ (fun x => graphF x+graphG x) 3 ∧
    HasDerivAt (fun x => graphF x+graphG x) 1 4 := by
  refine ⟨(dadd graphFAtOne graphGAtOne).congr_deriv (by norm_num), ?_,
    (dadd graphFAtFour (graphGFlat 4 (by norm_num))).congr_deriv (by norm_num)⟩
  intro h
  apply graphFCorner
  have k := h.sub (graphGFlat 3 (by norm_num)).differentiableAt
  apply k.congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (add_sub_cancel_right (graphF x) (graphG x)).symm

theorem exercise131 :
    HasDerivAt (fun x => graphF x*graphG x) 2 1 ∧
    ¬ DifferentiableAt ℝ (fun x => graphF x*graphG x) 3 ∧
    HasDerivAt (fun x => graphF x*graphG x) 2.5 4 := by
  refine ⟨(dmul graphFAtOne graphGAtOne).congr_deriv (by norm_num [graphF,graphG]), ?_,
    (dmul graphFAtFour (graphGFlat 4 (by norm_num))).congr_deriv (by norm_num [graphF,graphG])⟩
  intro h
  apply graphFCorner
  have k := h.div (graphGFlat 3 (by norm_num)).differentiableAt (by norm_num [graphG])
  apply k.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (2.5 : ℝ) < 3 by norm_num)] with x hx
  change graphF x = graphF x*graphG x/graphG x
  have hg : graphG x ≠ 0 := by rw [graphG, if_neg (not_le.mpr (show 2.5 < x from hx))]; norm_num
  exact (mul_div_cancel_right₀ _ hg).symm

theorem exercise132 :
    HasDerivAt (fun x => graphF x/graphG x) (-4) 1 ∧
    ¬ DifferentiableAt ℝ (fun x => graphF x/graphG x) 3 ∧
    HasDerivAt (fun x => graphF x/graphG x) (2/5) 4 := by
  refine ⟨(ddiv graphFAtOne graphGAtOne (by norm_num [graphG])).congr_deriv
    (by norm_num [graphF,graphG]), ?_,
    (ddiv graphFAtFour (graphGFlat 4 (by norm_num)) (by norm_num [graphG])).congr_deriv
    (by norm_num [graphF,graphG])⟩
  intro h
  apply graphFCorner
  have k := h.mul (graphGFlat 3 (by norm_num)).differentiableAt
  apply k.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (2.5 : ℝ) < 3 by norm_num)] with x hx
  change graphF x = graphF x/graphG x*graphG x
  have hg : graphG x ≠ 0 := by rw [graphG, if_neg (not_le.mpr (show 2.5 < x from hx))]; norm_num
  exact (div_mul_cancel₀ _ hg).symm


theorem exercise133 : Tangent (fun u : ℝ => 2*u^3+3*u-u^2) (2) (23) (-28) := by
  constructor
  · apply (dsub (dadd (dmul (hasDerivAt_const (2 : ℝ) (2 : ℝ)) (dpow (hasDerivAt_id' (2 : ℝ)) 3)) (dmul (hasDerivAt_const (2 : ℝ) (3 : ℝ)) (hasDerivAt_id' (2 : ℝ)))) (dpow (hasDerivAt_id' (2 : ℝ)) 2)).congr_deriv
    norm_num
  · norm_num

theorem exercise134 : Tangent (fun u : ℝ => 1/u-u^2) (1) (-3) (3) := by
  constructor
  · apply (dsub (ddiv (hasDerivAt_const (1 : ℝ) (1 : ℝ)) (hasDerivAt_id' (1 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' (1 : ℝ)) 2)).congr_deriv
    norm_num
  · norm_num

theorem exercise135 : Tangent (fun u : ℝ => u^2-u^12+3*u+2) (0) (3) (2) := by
  constructor
  · apply (dadd (dadd (dsub (dpow (hasDerivAt_id' (0 : ℝ)) 2) (dpow (hasDerivAt_id' (0 : ℝ)) 12)) (dmul (hasDerivAt_const (0 : ℝ) (3 : ℝ)) (hasDerivAt_id' (0 : ℝ)))) (hasDerivAt_const (0 : ℝ) (2 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem exercise137 : Tangent (fun u : ℝ => 2*u^3+4*u^2-5*u-3) (-1) (-7) (-3) := by
  constructor
  · apply (dsub (dsub (dadd (dmul (hasDerivAt_const (-1 : ℝ) (2 : ℝ)) (dpow (hasDerivAt_id' (-1 : ℝ)) 3)) (dmul (hasDerivAt_const (-1 : ℝ) (4 : ℝ)) (dpow (hasDerivAt_id' (-1 : ℝ)) 2))) (dmul (hasDerivAt_const (-1 : ℝ) (5 : ℝ)) (hasDerivAt_id' (-1 : ℝ)))) (hasDerivAt_const (-1 : ℝ) (3 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem exercise138 : Tangent (fun u : ℝ => u^2+4/u-10) (8) (255/16) (-73) := by
  constructor
  · apply (dsub (dadd (dpow (hasDerivAt_id' (8 : ℝ)) 2) (ddiv (hasDerivAt_const (8 : ℝ) (4 : ℝ)) (hasDerivAt_id' (8 : ℝ)) (by norm_num))) (hasDerivAt_const (8 : ℝ) (10 : ℝ))).congr_deriv
    norm_num
  · norm_num

theorem exercise139 : Tangent (fun u : ℝ => (3*u-u^2)*(3-u-u^2)) (1) (-5) (7) := by
  constructor
  · apply (dmul (dsub (dmul (hasDerivAt_const (1 : ℝ) (3 : ℝ)) (hasDerivAt_id' (1 : ℝ))) (dpow (hasDerivAt_id' (1 : ℝ)) 2)) (dsub (dsub (hasDerivAt_const (1 : ℝ) (3 : ℝ)) (hasDerivAt_id' (1 : ℝ))) (dpow (hasDerivAt_id' (1 : ℝ)) 2))).congr_deriv
    norm_num
  · norm_num

theorem exercise140 : Tangent (fun u : ℝ => u^3) (9) (243) (-1458) := by
  constructor
  · apply (dpow (hasDerivAt_id' (9 : ℝ)) 3).congr_deriv
    norm_num
  · norm_num

theorem exercise141 : Tangent (fun u : ℝ => 6/(u-1)) (3) (-3/2) (15/2) := by
  constructor
  · apply (ddiv (hasDerivAt_const (3 : ℝ) (6 : ℝ)) (dsub (hasDerivAt_id' (3 : ℝ)) (hasDerivAt_const (3 : ℝ) (1 : ℝ))) (by norm_num)).congr_deriv
    norm_num
  · norm_num

/-- On the negative half-line, the real two-thirds power is the
two-thirds power of the positive magnitude. -/
theorem exercise136 : Tangent (fun u : ℝ => 1/u-(-u)^((2:ℝ)/3)) (-1) (-1/3) (-7/3) := by
  constructor
  · have h : HasDerivAt (fun u : ℝ => -u) (-1) (-1) := (hasDerivAt_id' (-1 : ℝ)).neg
    have k := h.rpow_const (p := (2 : ℝ)/3) (Or.inl (by norm_num))
    apply (dsub (ddiv (law2 1 (-1)) (hasDerivAt_id' (-1 : ℝ)) (by norm_num)) k).congr_deriv
    norm_num
  · norm_num

/-- A nonhorizontal tangent through (6,0) must meet the cubic at x = 9.
The horizontal axis itself has no unique x-intercept. -/
theorem exercise140Unique (a : ℝ) (nz : a ≠ 0)
    (passes : a^3+3*a^2*(6-a) = 0) : a = 9 := by
  have h : a^2*(a-9) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nz))

theorem exercise141Unique (a : ℝ) (hn : a-1 ≠ 0)
    (passes : 6/(a-1)-6/(a-1)^2*(3-a) = 3) : a = 3 := by
  field_simp at passes
  nlinarith

theorem exercise142 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3+u^2-u-1) (3*x^2+2*x-1) (x) := by
  apply (dsub (dsub (dadd (dpow (hasDerivAt_id' x) 3) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise142Points (x : ℝ) :
    (3*x^2+2*x-1 = 0 ↔ x = -1 ∨ x = 1/3) ∧
    (3*x^2+2*x-1 = -1 ↔ x = 0 ∨ x = -2/3) ∧
    (let f := fun u : ℝ => u^3+u^2-u-1
     f (-1) = 0 ∧ f (1/3) = -32/27 ∧ f 0 = -1 ∧ f (-2/3) = -5/27) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [show 3*x^2+2*x-1 = (x+1)*(3*x-1) by ring, mul_eq_zero]
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  · have e : 3*x^2+2*x-1 = -1 ↔ x*(3*x+2) = 0 := by constructor <;> intro h <;> linarith
    rw [e, mul_eq_zero]
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · right; linarith
    · exact Or.inl h
    · right; linarith

theorem exercise143 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -3*u^2+9*u-1) (-6*x+9) (x) := by
  apply (dsub (dadd (dmul ((hasDerivAt_const x (3 : ℝ))).neg (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise143Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => -6*u+9) (-6) (x) := by
  apply (dadd (dmul ((hasDerivAt_const x (6 : ℝ))).neg (hasDerivAt_id' x)) (hasDerivAt_const x (9 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise144 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-6*u^2+9*u) (3*(x-1)*(x-3)) (x) := by
  apply (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise144Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u-1)*(u-3)) (6*x-12) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise145 :
    HasDerivAt (fun u : ℝ => u^2/(u^2+2)) (12/121) (3) := by
  apply (ddiv (dpow (hasDerivAt_id' (3 : ℝ)) 2) (dadd (dpow (hasDerivAt_id' (3 : ℝ)) 2) (hasDerivAt_const (3 : ℝ) (2 : ℝ))) (by norm_num)).congr_deriv
  norm_num

theorem exercise146 :
    HasDerivAt (fun u : ℝ => (8*u+3)/(0.2*u^2+1)) (-164/441) (10) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const (10 : ℝ) (8 : ℝ)) (hasDerivAt_id' (10 : ℝ))) (hasDerivAt_const (10 : ℝ) (3 : ℝ))) (dadd (dmul (hasDerivAt_const (10 : ℝ) (0.2 : ℝ)) (dpow (hasDerivAt_id' (10 : ℝ)) 2)) (hasDerivAt_const (10 : ℝ) (1 : ℝ))) (by norm_num)).congr_deriv
  norm_num

theorem exercise147 (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun u : ℝ => (2*u^2+u)/(u^3+50)) ((-2*x^4-2*x^3+200*x+50)/(x^3+50)^2) (x) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_id' x)) (dadd (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (50 : ℝ))) (by positivity)).congr_deriv
  norm_num <;> ring

theorem exercise148 :
    HasDerivAt (fun u : ℝ => (u^3+2*u+3)/u^2) (-1/4) (2) := by
  apply (ddiv (dadd (dadd (dpow (hasDerivAt_id' (2 : ℝ)) 3) (dmul (hasDerivAt_const (2 : ℝ) (2 : ℝ)) (hasDerivAt_id' (2 : ℝ)))) (hasDerivAt_const (2 : ℝ) (3 : ℝ))) (dpow (hasDerivAt_id' (2 : ℝ)) 2) (by norm_num)).congr_deriv
  norm_num

theorem exercise149 (k m n x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => k*m*n/u^2) (-2*k*m*n/x^3) (x) := by
  apply (ddiv (dmul (dmul (law2 k x) (hasDerivAt_const x (m : ℝ))) (hasDerivAt_const x (n : ℝ))) (dpow (hasDerivAt_id' x) 2) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise143Data :
    (-3 : ℝ)*1^2+9*1-1 = 5 ∧ (-6 : ℝ)*1+9 = 3 := by norm_num

theorem exercise144Stops (t : ℝ) :
    (3*(t-1)*(t-3) = 0 ↔ t = 1 ∨ t = 3) ∧
    (6 : ℝ)*1-12 = -6 ∧ (6 : ℝ)*3-12 = 6 := by
  norm_num [mul_eq_zero, sub_eq_zero]

/-- Three million initially. The negative derivative at year ten
is measured in millions of fish per year. -/
theorem exercise146Initial : ((8 : ℝ)*0+3)/(0.2*0^2+1) = 3 ∧ (-164 : ℝ)/441 < 0 := by norm_num

/-- Negative concentration rates in mg/L per hour at the sampled times
approach zero in magnitude over these samples. -/
def concentrationRate (t : ℝ) := (-2*t^4-2*t^3+200*t+50)/(t^3+50)^2

theorem exercise147Samples :
    concentrationRate 8 = -7566/315844 ∧
    concentrationRate 12 = -42478/3161284 ∧
    concentrationRate 24 = -686350/192487876 ∧
    concentrationRate 36 = -3445294/2181450436 ∧
    concentrationRate 8 < concentrationRate 12 ∧ concentrationRate 12 < concentrationRate 24 ∧
    concentrationRate 24 < concentrationRate 36 ∧ concentrationRate 36 < 0 := by
  norm_num [concentrationRate]

/-- Force derivative in newtons per metre for the specified masses. -/
theorem exercise149Numeric :
    HasDerivAt (fun d : ℝ => (6.67/10^11)*1000*1000/d^2) (-1.334/10^7) 10 :=
  (exercise149 (6.67/10^11) 1000 1000 10 (by norm_num)).congr_deriv (by norm_num)


/-! ## §3.4. Rates of change, PDF pp. 54–64 -/

def estimate (value rate increment : ℝ) := value+rate*increment

/-- Equation 3.10. The residual of the tangent estimate divided by the
increment tends to zero. This does not equate an estimate with an observation. -/
theorem firstOrderEstimate (f : ℝ → ℝ) (x v : ℝ) (d : HasDerivAt f v x) :
    Tendsto (fun h => (f (x+h)-estimate (f x) v h)/h) (𝓝[≠] 0) (𝓝 0) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp d).sub_const v
  rw [sub_self] at h
  apply h.congr'
  have nz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 := self_mem_nhdsWithin
  filter_upwards [nz] with t ht
  change t⁻¹*(f (x+t)-f x)-v = (f (x+t)-estimate (f x) v t)/t
  unfold estimate
  field_simp <;> ring

theorem example33 : estimate 2 5 (3.2-3) = 3 := by norm_num [estimate]
theorem checkpoint21 : estimate (-5) 6 (10.1-10) = -4.4 := by norm_num [estimate]

theorem example34 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -16*u^2+64) (-32*x) (x) := by
  apply (dadd (dmul ((hasDerivAt_const x (16 : ℝ))).neg (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (64 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example35 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-4*u+2) (3*x^2-4) (x) := by
  apply (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (2 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example35Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2-4) (6*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (4 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example36 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-9*u^2+24*u+4) (3*(x-2)*(x-4)) (x) := by
  apply (dadd (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (9 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (24 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))).congr_deriv
  norm_num <;> ring

theorem checkpoint22 :
    HasDerivAt (fun u : ℝ => u^2-5*u+1) (1) (3) := by
  apply (dadd (dsub (dpow (hasDerivAt_id' (3 : ℝ)) 2) (dmul (hasDerivAt_const (3 : ℝ) (5 : ℝ)) (hasDerivAt_id' (3 : ℝ)))) (hasDerivAt_const (3 : ℝ) (1 : ℝ))).congr_deriv
  norm_num

theorem example38 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(9-0.03*u)) (9-0.06*x) (x) := by
  apply (dmul (hasDerivAt_id' x) (dsub (hasDerivAt_const x (9 : ℝ)) (dmul (hasDerivAt_const x (0.03 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring

theorem checkpoint24 :
    HasDerivAt (fun u : ℝ => -0.03*u^2+8*u-50) (2) (100) := by
  apply (dsub (dadd (dmul ((hasDerivAt_const (100 : ℝ) (0.03 : ℝ))).neg (dpow (hasDerivAt_id' (100 : ℝ)) 2)) (dmul (hasDerivAt_const (100 : ℝ) (8 : ℝ)) (hasDerivAt_id' (100 : ℝ)))) (hasDerivAt_const (100 : ℝ) (50 : ℝ))).congr_deriv
  norm_num

theorem example34Impact (t : ℝ) (ht : 0 ≤ t) :
    (-16*t^2+64 = 0 ↔ t = 2) ∧ (-32 : ℝ)*2 = -64 ∧ ((0 : ℝ)-64)/(2-0) = -32 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- Leftward with decreasing speed. -/
theorem example35AtOne : (3 : ℝ)*1^2-4 = -1 ∧ (6 : ℝ)*1 = 6 ∧ (-1 : ℝ)*6 < 0 := by norm_num

theorem example36Motion (t : ℝ) :
    (3*(t-2)*(t-4) = 0 ↔ t = 2 ∨ t = 4) ∧
    (0 < 3*(t-2)*(t-4) ↔ t < 2 ∨ 4 < t) ∧
    (3*(t-2)*(t-4) < 0 ↔ 2 < t ∧ t < 4) := by
  refine ⟨by norm_num [mul_eq_zero, sub_eq_zero], ?_, ?_⟩
  · constructor
    · intro h; by_contra! k; nlinarith [mul_nonneg (sub_nonneg.mpr k.1) (sub_nonneg.mpr k.2)]
    · rintro (h|h)
      · nlinarith [mul_pos (show 0 < 2-t by linarith) (show 0 < 4-t by linarith)]
      · nlinarith [mul_pos (show 0 < t-2 by linarith) (show 0 < t-4 by linarith)]
  · constructor
    · intro h; constructor <;> nlinarith [sq_nonneg (t-2), sq_nonneg (t-4)]
    · rintro ⟨h,k⟩; nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]

theorem example36Positions :
    let s := fun t : ℝ => t^3-9*t^2+24*t+4
    s 0 = 4 ∧ s 2 = 24 ∧ s 4 = 20 := by norm_num

/-- Secant-based estimate in people, with constant rate over the projection. -/
theorem example37 : estimate 10000 ((30000-10000)/5) 2 = 18000 := by norm_num [estimate]
theorem checkpoint23 : estimate 3000 100 3 = 3300 := by norm_num [estimate]

theorem example38Comparison :
    let R := fun x : ℝ => x*(9-0.03*x)
    (9 : ℝ)-0.06*100 = 3 ∧ R 101-R 100 = 2.97 := by norm_num

/-! ### Exercises 150–159. Velocity and acceleration

On intervals with nonzero velocity, speed increases when v*a is
positive and decreases when v*a is negative, since (v²)' = 2va.
-/

theorem speedSquaredDerivative (v : ℝ → ℝ) (a t : ℝ) (h : HasDerivAt v a t) :
    HasDerivAt (fun x => v x^2) (2*(v t*a)) t :=
  (dpow h 2).congr_deriv (by norm_num <;> ring)

theorem exercise150 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3-3*u^2-12*u+8) (6*(x+1)*(x-2)) (x) := by
  apply (dadd (dsub (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (12 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (8 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise150Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 6*(u+1)*(u-2)) (12*x-6) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (6 : ℝ)) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise151 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3-15*u^2+36*u-10) (6*(x-2)*(x-3)) (x) := by
  apply (dsub (dadd (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (15 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (36 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (10 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise151Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 6*(u-2)*(u-3)) (12*x-30) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (6 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise152 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u/(1+u^2)) ((1-x^2)/(1+x^2)^2) (x) := by
  apply (ddiv (hasDerivAt_id' x) (dadd (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by positivity)).congr_deriv
  norm_num <;> ring

theorem exercise152Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1-u^2)/(1+u^2)^2) (2*x*(x^2-3)/(1+x^2)^3) (x) := by
  apply (ddiv (dsub (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dpow (dadd (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) 2) (by positivity)).congr_deriv
  have h : 0 < 1+x^2 := by positivity
  norm_num <;> field_simp <;> ring

theorem exercise153 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -16*u^2+560*u) (560-32*x) (x) := by
  apply (dadd (dmul ((hasDerivAt_const x (16 : ℝ))).neg (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (560 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise153Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 560-32*u) (-32) (x) := by
  apply (dsub (hasDerivAt_const x (560 : ℝ)) (dmul (hasDerivAt_const x (32 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise154 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -16*u^2-8*u+64) (-32*x-8) (x) := by
  apply (dadd (dsub (dmul ((hasDerivAt_const x (16 : ℝ))).neg (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (64 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise155 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2-3*u-4) (2*x-3) (x) := by
  apply (dsub (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise156 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^3-7*u) (9*x^2-7) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise156Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 9*u^2-7) (18*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (9 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (7 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise157 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -16*u^2+100*u+85) (100-32*x) (x) := by
  apply (dadd (dadd (dmul ((hasDerivAt_const x (16 : ℝ))).neg (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (100 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (85 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise157Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 100-32*u) (-32) (x) := by
  apply (dsub (hasDerivAt_const x (100 : ℝ)) (dmul (hasDerivAt_const x (32 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise158 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-8*u) (3*x^2-8) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise158Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2-8) (6*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (8 : ℝ))).congr_deriv
  norm_num <;> ring


/-- Sign chart for three distinct zeros, in increasing order. -/
theorem threeZeros (a b c t : ℝ) (ab : a < b) (bc : b < c) :
    (0 < (t-a)*(t-b)*(t-c) ↔ (a < t ∧ t < b) ∨ c < t) ∧
    ((t-a)*(t-b)*(t-c) < 0 ↔ t < a ∨ (b < t ∧ t < c)) := by
  simp only [mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  grind

theorem exercise150Intervals (t : ℝ) :
    let w := 6*(t+1)*(t-2)*(12*t-6)
    (0 < w ↔ (-1 < t ∧ t < 0.5) ∨ 2 < t) ∧
    (w < 0 ↔ t < -1 ∨ (0.5 < t ∧ t < 2)) := by
  have e : 6*(t+1)*(t-2)*(12*t-6) = 72*((t-(-1))*(t-0.5)*(t-2)) := by ring
  dsimp only
  rw [e, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 72),
    show ∀ z : ℝ, 72*z < 0 ↔ z < 0 by intro z; constructor <;> intro k <;> linarith]
  exact threeZeros _ _ _ _ (by norm_num) (by norm_num)

theorem exercise151Intervals (t : ℝ) :
    let w := 6*(t-2)*(t-3)*(12*t-30)
    (0 < w ↔ (2 < t ∧ t < 2.5) ∨ 3 < t) ∧
    (w < 0 ↔ t < 2 ∨ (2.5 < t ∧ t < 3)) := by
  have e : 6*(t-2)*(t-3)*(12*t-30) = 72*((t-2)*(t-2.5)*(t-3)) := by ring
  dsimp only
  rw [e, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 72),
    show ∀ z : ℝ, 72*z < 0 ↔ z < 0 by intro z; constructor <;> intro k <;> linarith]
  exact threeZeros _ _ _ _ (by norm_num) (by norm_num)

/-- For nonnegative times, squared-time intervals avoid rounded endpoints. -/
theorem exercise152Intervals (t : ℝ) (ht : 0 ≤ t) :
    let w := (1-t^2)/(1+t^2)^2*(2*t*(t^2-3)/(1+t^2)^3)
    (0 < w ↔ 1 < t^2 ∧ t^2 < 3) ∧
    (w < 0 ↔ 0 < t ∧ (t^2 < 1 ∨ 3 < t^2)) := by
  have hp : 0 < 1+t^2 := by positivity
  have h : 0 < (1+t^2)^5 := by positivity
  have e : (1-t^2)/(1+t^2)^2*(2*t*(t^2-3)/(1+t^2)^3) =
      (2*t*((1-t^2)*(t^2-3)))/(1+t^2)^5 := by field_simp <;> ring
  dsimp only
  rw [e, div_pos_iff_of_pos_right h, div_lt_iff₀ h, zero_mul]
  have z : t = 0 → t^2 = 0 := by intro hz; rw [hz]; norm_num
  simp only [mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  grind

theorem exercise153AtThree :
    HasDerivAt (fun t : ℝ => -16*t^2+560*t) 464 3 ∧
    HasDerivAt (fun t : ℝ => 560-32*t) (-32) 3 :=
  ⟨(exercise153 3).congr_deriv (by norm_num), exercise153Acceleration 3⟩

theorem exercise154Impact (t : ℝ) (ht : 0 ≤ t) :
    (-16*t^2-8*t+64 = 0 ↔ t = (Real.sqrt 65-1)/4) ∧
    (-16*t^2-8*t+64 = 0 → -32*t-8 = -8*Real.sqrt 65) := by
  have h : -16*t^2-8*t+64 = 0 ↔ t = (Real.sqrt 65-1)/4 := by
    have e := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)
    constructor
    · intro k
      have m : (4*t+1)^2 = 65 := by nlinarith
      have eq := congrArg Real.sqrt m
      rw [Real.sqrt_sq (by linarith : 0 ≤ 4*t+1)] at eq
      linarith
    · intro k; rw [k]; nlinarith
  exact ⟨h, fun k => by linarith [h.mp k]⟩

theorem exercise155Crossings (t : ℝ) (ht : 0 ≤ t) :
    (t^2-3*t-4 = 0 ↔ t = 4) ∧ (t^2-3*t-4 = 14 ↔ t = 6) ∧
    (2 : ℝ)*4-3 = 5 ∧ (2 : ℝ)*6-3 = 9 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · constructor
    · intro h
      have e : (t+1)*(t-4) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
    · intro h; rw [h]; norm_num
  · constructor
    · intro h
      have e : (t+3)*(t-6) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
    · intro h; rw [h]; norm_num

theorem exercise156Values (t : ℝ) (ht : 0 ≤ t) :
    (9 : ℝ)*1^2-7 = 2 ∧ (18 : ℝ)*1 = 18 ∧
    (9*t^2-7 = 0 → 18*t = 6*Real.sqrt 7) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  have e : (3*t)^2 = 7 := by linarith
  have u := congrArg Real.sqrt e
  rw [Real.sqrt_sq (by linarith : 0 ≤ 3*t)] at u
  linarith

theorem exercise157Values :
    let v := fun t : ℝ => 100-32*t
    v 0.5 = 84 ∧ v 5.75 = -84 ∧ |v 0.5| = 84 ∧ |v 5.75| = 84 ∧
    HasDerivAt v (-32) 0.5 ∧ HasDerivAt v (-32) 1.5 := by
  refine ⟨?_, ?_, ?_, ?_, exercise157Acceleration _, exercise157Acceleration _⟩ <;> norm_num

theorem exercise157Peak (t : ℝ) :
    -16*t^2+100*t+85 = 241.25-16*(t-3.125)^2 ∧
    -16*t^2+100*t+85 ≤ 241.25 ∧
    (-16*t^2+100*t+85 = 241.25 ↔ t = 3.125) := by
  refine ⟨by ring, by nlinarith [sq_nonneg (t-3.125)], ?_⟩
  constructor
  · intro h
    have e : (t-3.125)*(t-3.125) = 0 := by linarith
    rcases mul_eq_zero.mp e with k|k <;> linarith
  · intro h; rw [h]; norm_num

theorem exercise157Impact (t : ℝ) (ht : 0 ≤ t) :
    (-16*t^2+100*t+85 = 0 ↔ t = (25+Real.sqrt 965)/8) ∧
    (-16*t^2+100*t+85 = 0 → 100-32*t = -4*Real.sqrt 965) := by
  have e : -16*t^2+100*t+85 = 0 ↔ t = (25+Real.sqrt 965)/8 := by
    have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 965)
    constructor
    · intro h
      have p : 0 < 8*t-25 := by
        by_contra! hle
        nlinarith [mul_nonneg ht (show 0 ≤ 25-8*t by linarith)]
      have k := congrArg Real.sqrt (show (8*t-25)^2 = 965 by nlinarith)
      rw [Real.sqrt_sq p.le] at k
      linarith
    · intro h; rw [h]; nlinarith
  exact ⟨e, fun h => by linarith [e.mp h]⟩

theorem exercise158Directions (t : ℝ) :
    (t^3-8*t = 0 ↔ t = 0 ∨ t^2 = 8) ∧
    (6*t = 0 → 3*t^2-8 = -8) ∧ (t^2 = 8 → 3*t^2-8 = 16) ∧
    (0 < (3*t^2-8)*(6*t) ↔ (t^2 > 8/3 ∧ 0 < t) ∨ (t^2 < 8/3 ∧ t < 0)) ∧
    ((3*t^2-8)*(6*t) < 0 ↔ (t^2 < 8/3 ∧ 0 < t) ∨ (t^2 > 8/3 ∧ t < 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show t^3-8*t = t*(t^2-8) by ring, mul_eq_zero, sub_eq_zero]
  · intro h; rw [show t = 0 by linarith]; norm_num
  · intro h; linarith
  · rw [mul_pos_iff]; grind
  · rw [mul_neg_iff]; grind


/-- Exercise 159. The figure on p. 61 admits many interpolations.
Use the parabolic arcs through the indicated endpoints and extrema,
and the constant middle segment. The corners at 2 and 5 are excluded. -/
def position159 (t : ℝ) :=
  if t < 2 then 3*t-t^2 else if t < 5 then 2 else (t-6)^2+1
def velocity159 (t : ℝ) :=
  if t < 2 then 3-2*t else if t < 5 then 0 else 2*(t-6)

theorem leftArc (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u-u^2) (3-2*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem rightArc (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-6)^2+1) (2*(x-6)) (x) := by
  apply (dadd (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (6 : ℝ))) 2) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem leftRate (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3-2*u) (-2) (x) := by
  apply (dsub (hasDerivAt_const x (3 : ℝ)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem rightRate (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*(u-6)) (2) (x) := by
  apply (dmul (hasDerivAt_const x (2 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (6 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise159 (t : ℝ) :
    (t < 2 → HasDerivAt position159 (3-2*t) t ∧ HasDerivAt velocity159 (-2) t) ∧
    (2 < t → t < 5 → HasDerivAt position159 0 t ∧ HasDerivAt velocity159 0 t) ∧
    (5 < t → HasDerivAt position159 (2*(t-6)) t ∧ HasDerivAt velocity159 2 t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine ⟨(leftArc t).congr_of_eventuallyEq ?_, (leftRate t).congr_of_eventuallyEq ?_⟩ <;>
      filter_upwards [Iio_mem_nhds h] with x hx <;> exact if_pos (show x < 2 from hx)
  · intro h k
    refine ⟨(law2 2 t).congr_of_eventuallyEq ?_, (law2 0 t).congr_of_eventuallyEq ?_⟩ <;>
      filter_upwards [Ioo_mem_nhds h k] with x hx <;>
      simp [position159, velocity159, not_lt.mpr hx.1.le, hx.2]
  · intro h
    refine ⟨(rightArc t).congr_of_eventuallyEq ?_, (rightRate t).congr_of_eventuallyEq ?_⟩ <;>
      filter_upwards [Ioi_mem_nhds h] with x hx <;>
      simp [position159, velocity159, show ¬ x < 2 by linarith [show 5 < x from hx],
        not_lt.mpr (le_of_lt (show 5 < x from hx))]

theorem exercise159Signs (t : ℝ) :
    (0 < 3-2*t ↔ t < 1.5) ∧ (0 < 2*(t-6) ↔ 6 < t) ∧
    ((3-2*t)*(-2) < 0 ↔ t < 1.5) ∧ (0 < (3-2*t)*(-2) ↔ 1.5 < t) ∧
    ((2*(t-6))*2 < 0 ↔ t < 6) ∧ (0 < (2*(t-6))*2 ↔ 6 < t) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals constructor <;> intro h <;> linarith

/-! ### Exercises 160–166. Marginal quantities and annual rates -/

theorem exercise160 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 200+7/u+u^2/7) (-7/x^2+2*x/7) (x) := by
  apply (dadd (dadd (hasDerivAt_const x (200 : ℝ)) (ddiv (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x) (by positivity))) (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (7 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise161 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(10-0.001*u)) (10-0.002*x) (x) := by
  apply (dmul (hasDerivAt_id' x) (dsub (hasDerivAt_const x (10 : ℝ)) (dmul (hasDerivAt_const x (0.001 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring

theorem exercise162 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 30*u-0.3*u^2-250) (30-0.6*x) (x) := by
  apply (dsub (dsub (dmul (hasDerivAt_const x (30 : ℝ)) (hasDerivAt_id' x)) (dmul (hasDerivAt_const x (0.3 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_const x (250 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise163Cost (x : ℝ) :
    HasDerivAt (fun u : ℝ => 75000+65*u) (65) (x) := by
  apply (dadd (hasDerivAt_const x (75000 : ℝ)) (dmul (hasDerivAt_const x (65 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise163 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(143-0.03*u)) (143-0.06*x) (x) := by
  apply (dmul (hasDerivAt_id' x) (dsub (hasDerivAt_const x (143 : ℝ)) (dmul (hasDerivAt_const x (0.03 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring

theorem exercise163Profit (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(143-0.03*u)-(75000+65*u)) (78-0.06*x) (x) := by
  apply (dsub (dmul (hasDerivAt_id' x) (dsub (hasDerivAt_const x (143 : ℝ)) (dmul (hasDerivAt_const x (0.03 : ℝ)) (hasDerivAt_id' x)))) (dadd (hasDerivAt_const x (75000 : ℝ)) (dmul (hasDerivAt_const x (65 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring

theorem exercise164 (x : ℝ) :
    HasDerivAt (fun u : ℝ => -1/3*u^3+64*u+3000) (64-x^2) (x) := by
  apply (dadd (dadd (dmul (ddiv ((hasDerivAt_const x (1 : ℝ))).neg (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (64 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (3000 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise164Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 64-u^2) (-2*x) (x) := by
  apply (dsub (hasDerivAt_const x (64 : ℝ)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise165 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3000*(1+4*u/(u^2+100))) (12000*(100-x^2)/(x^2+100)^2) (x) := by
  apply (dmul (hasDerivAt_const x (3000 : ℝ)) (dadd (hasDerivAt_const x (1 : ℝ)) (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (100 : ℝ))) (by positivity)))).congr_deriv
  norm_num <;> ring

theorem exercise165Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 12000*(100-u^2)/(u^2+100)^2) (24000*x*(x^2-300)/(x^2+100)^3) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (12000 : ℝ)) (dsub (hasDerivAt_const x (100 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dpow (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (100 : ℝ))) 2) (by positivity)).congr_deriv
  have h : 0 < x^2+100 := by positivity
  norm_num <;> field_simp <;> ring

theorem exercise166 (m v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => m*v^2/u) (-m*v^2/x^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (m : ℝ)) (dpow (hasDerivAt_const x (v : ℝ)) 2)) (hasDerivAt_id' x) (by positivity)).congr_deriv
  norm_num <;> ring

theorem exercise160Costs :
    let C := fun x : ℝ => 200+7/x+x^2/7
    (-7 : ℝ)/12^2+2*12/7 = 3407/1008 ∧ C 13-C 12 = 25/7-7/156 := by norm_num

theorem exercise161Marginal : (10 : ℝ)-0.002*2000 = 6 ∧ (10 : ℝ)-0.002*5000 = 0 := by norm_num

/-- The thirtieth sale changes output from 29 to 30. -/
theorem exercise162Comparison :
    let P := fun x : ℝ => 30*x-0.3*x^2-250
    P 30-P 29 = 12.3 ∧ (30 : ℝ)-0.6*29 = 12.6 := by norm_num

/-- Revenue and profit rise at 1000 and fall at 4000 units. -/
theorem exercise163Rates :
    (143 : ℝ)-0.06*1000 = 83 ∧ (143 : ℝ)-0.06*4000 = -97 ∧
    (78 : ℝ)-0.06*1000 = 18 ∧ (78 : ℝ)-0.06*4000 = -162 := by norm_num

/-- Population grows, with a decreasing growth rate in thousands per year. -/
theorem exercise164Rates :
    let v := fun t : ℝ => 64-t^2
    let a := fun t : ℝ => -2*t
    v 1 = 63 ∧ v 2 = 60 ∧ v 3 = 55 ∧ v 4 = 48 ∧
    a 1 = -2 ∧ a 2 = -4 ∧ a 3 = -6 ∧ a 4 = -8 := by norm_num

/-- The model changes from growth to decline at ten hours.
Positive acceleration at the later observations moderates the decline. -/
theorem exercise165Rates :
    let v := fun t : ℝ => 12000*(100-t^2)/(t^2+100)^2
    let a := fun t : ℝ => 24000*t*(t^2-300)/(t^2+100)^3
    v 0 = 120 ∧ v 10 = 0 ∧ v 20 = -14.4 ∧ v 30 = -9.6 ∧
    a 0 = 0 ∧ a 10 = -6 ∧ a 20 = 0.384 ∧ a 30 = 0.432 := by norm_num

theorem exercise166Numeric :
    HasDerivAt (fun r : ℝ => 1000*13.89^2/r) (-4.8233025) 200 :=
  (exercise166 1000 13.89 200 (by norm_num)).congr_deriv (by norm_num)


/-! ### Exercises 167–170. Least-squares regression

Each optimality proof splits the sum of squared residuals into the
fitted error and a sum of squares. This compares the fit with every
real polynomial in the indicated degree class. London times are years
since 1800 and population is in millions. Sensor times are seconds,
with positive displacement upward in metres.
-/

def londonLoss (f : ℝ → ℝ) : ℝ :=
  (f 1-(0.8795))^2 +
  (f 11-(1.04))^2 +
  (f 21-(1.264))^2 +
  (f 31-(1.516))^2 +
  (f 41-(1.661))^2 +
  (f 51-(2))^2 +
  (f 61-(2.634))^2 +
  (f 71-(3.272))^2 +
  (f 81-(3.911))^2 +
  (f 91-(4.422))^2

def londonGap (f g : ℝ → ℝ) : ℝ :=
  (f 1-g 1)^2 +
  (f 11-g 11)^2 +
  (f 21-g 21)^2 +
  (f 31-g 31)^2 +
  (f 41-g 41)^2 +
  (f 51-g 51)^2 +
  (f 61-g 61)^2 +
  (f 71-g 71)^2 +
  (f 81-g 81)^2 +
  (f 91-g 91)^2

theorem londonGapNonneg (f g : ℝ → ℝ) : 0 ≤ londonGap f g := by
  unfold londonGap
  positivity

def sensorLoss (f : ℝ → ℝ) : ℝ :=
  (f 0-(0))^2 +
  (f 1-(-1))^2 +
  (f 2-(-2))^2 +
  (f 3-(-5))^2 +
  (f 4-(-7))^2 +
  (f 5-(-14))^2

def sensorGap (f g : ℝ → ℝ) : ℝ :=
  (f 0-g 0)^2 +
  (f 1-g 1)^2 +
  (f 2-g 2)^2 +
  (f 3-g 3)^2 +
  (f 4-g 4)^2 +
  (f 5-g 5)^2

theorem sensorGapNonneg (f g : ℝ → ℝ) : 0 ≤ sensorGap f g := by
  unfold sensorGap
  positivity

def fit167 (x : ℝ) : ℝ := (282457/660000)+(5257/132000)*x

set_option maxHeartbeats 1500000 in
theorem exercise167 (a b : ℝ) :
    londonLoss fit167 ≤ londonLoss (fun x => (a)+(b)*x) := by
  let f := fun x : ℝ => (a)+(b)*x
  have e : londonLoss f = londonLoss fit167+londonGap f fit167 := by
    unfold londonLoss londonGap fit167 f
    ring
  change londonLoss fit167 ≤ londonLoss f
  rw [e]
  exact le_add_of_nonneg_right (londonGapNonneg f fit167)

theorem exercise167Rate (x : ℝ) :
    HasDerivAt (fun u : ℝ => (282457/660000)+(5257/132000)*u) ((1*(5257/132000))) (x) := by
  apply (dadd (ddiv (hasDerivAt_const x (282457 : ℝ)) (hasDerivAt_const x (660000 : ℝ)) (by norm_num)) (dmul (ddiv (hasDerivAt_const x (5257 : ℝ)) (hasDerivAt_const x (132000 : ℝ)) (by norm_num)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise167Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1*(5257/132000))) (0) (x) := by
  apply (dmul (hasDerivAt_const x (1 : ℝ)) (ddiv (hasDerivAt_const x (5257 : ℝ)) (hasDerivAt_const x (132000 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

def fit168 (x : ℝ) : ℝ := (24312851/26400000)+(939/200000)*x+(10081/26400000)*x^2

set_option maxHeartbeats 1500000 in
theorem exercise168 (a b c : ℝ) :
    londonLoss fit168 ≤ londonLoss (fun x => (a)+(b)*x+(c)*x^2) := by
  let f := fun x : ℝ => (a)+(b)*x+(c)*x^2
  have e : londonLoss f = londonLoss fit168+londonGap f fit168 := by
    unfold londonLoss londonGap fit168 f
    ring
  change londonLoss fit168 ≤ londonLoss f
  rw [e]
  exact le_add_of_nonneg_right (londonGapNonneg f fit168)

theorem exercise168Rate (x : ℝ) :
    HasDerivAt (fun u : ℝ => (24312851/26400000)+(939/200000)*u+(10081/26400000)*u^2) ((1*(939/200000))+(2*(10081/26400000))*x) (x) := by
  apply (dadd (dadd (ddiv (hasDerivAt_const x (24312851 : ℝ)) (hasDerivAt_const x (26400000 : ℝ)) (by norm_num)) (dmul (ddiv (hasDerivAt_const x (939 : ℝ)) (hasDerivAt_const x (200000 : ℝ)) (by norm_num)) (hasDerivAt_id' x))) (dmul (ddiv (hasDerivAt_const x (10081 : ℝ)) (hasDerivAt_const x (26400000 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise168Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1*(939/200000))+(2*(10081/26400000))*u) ((2*(10081/26400000))) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (1 : ℝ)) (ddiv (hasDerivAt_const x (939 : ℝ)) (hasDerivAt_const x (200000 : ℝ)) (by norm_num))) (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (ddiv (hasDerivAt_const x (10081 : ℝ)) (hasDerivAt_const x (26400000 : ℝ)) (by norm_num))) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

def fit169 (x : ℝ) : ℝ := (-5/14)+(61/140)*x+(-17/28)*x^2

set_option maxHeartbeats 1500000 in
theorem exercise169 (a b c : ℝ) :
    sensorLoss fit169 ≤ sensorLoss (fun x => (a)+(b)*x+(c)*x^2) := by
  let f := fun x : ℝ => (a)+(b)*x+(c)*x^2
  have e : sensorLoss f = sensorLoss fit169+sensorGap f fit169 := by
    unfold sensorLoss sensorGap fit169 f
    ring
  change sensorLoss fit169 ≤ sensorLoss f
  rw [e]
  exact le_add_of_nonneg_right (sensorGapNonneg f fit169)

theorem exercise169Rate (x : ℝ) :
    HasDerivAt (fun u : ℝ => (-5/14)+(61/140)*u+(-17/28)*u^2) ((1*(61/140))+(2*(-17/28))*x) (x) := by
  apply (dadd (dadd (ddiv ((hasDerivAt_const x (5 : ℝ))).neg (hasDerivAt_const x (14 : ℝ)) (by norm_num)) (dmul (ddiv (hasDerivAt_const x (61 : ℝ)) (hasDerivAt_const x (140 : ℝ)) (by norm_num)) (hasDerivAt_id' x))) (dmul (ddiv ((hasDerivAt_const x (17 : ℝ))).neg (hasDerivAt_const x (28 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise169Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1*(61/140))+(2*(-17/28))*u) ((2*(-17/28))) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (1 : ℝ)) (ddiv (hasDerivAt_const x (61 : ℝ)) (hasDerivAt_const x (140 : ℝ)) (by norm_num))) (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (ddiv ((hasDerivAt_const x (17 : ℝ))).neg (hasDerivAt_const x (28 : ℝ)) (by norm_num))) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

def fit170 (x : ℝ) : ℝ := (11/126)+(-1205/756)*x+(127/252)*x^2+(-4/27)*x^3

set_option maxHeartbeats 1500000 in
theorem exercise170 (a b c d : ℝ) :
    sensorLoss fit170 ≤ sensorLoss (fun x => (a)+(b)*x+(c)*x^2+(d)*x^3) := by
  let f := fun x : ℝ => (a)+(b)*x+(c)*x^2+(d)*x^3
  have e : sensorLoss f = sensorLoss fit170+sensorGap f fit170 := by
    unfold sensorLoss sensorGap fit170 f
    ring
  change sensorLoss fit170 ≤ sensorLoss f
  rw [e]
  exact le_add_of_nonneg_right (sensorGapNonneg f fit170)

theorem exercise170Rate (x : ℝ) :
    HasDerivAt (fun u : ℝ => (11/126)+(-1205/756)*u+(127/252)*u^2+(-4/27)*u^3) ((1*(-1205/756))+(2*(127/252))*x+(3*(-4/27))*x^2) (x) := by
  apply (dadd (dadd (dadd (ddiv (hasDerivAt_const x (11 : ℝ)) (hasDerivAt_const x (126 : ℝ)) (by norm_num)) (dmul (ddiv ((hasDerivAt_const x (1205 : ℝ))).neg (hasDerivAt_const x (756 : ℝ)) (by norm_num)) (hasDerivAt_id' x))) (dmul (ddiv (hasDerivAt_const x (127 : ℝ)) (hasDerivAt_const x (252 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))) (dmul (ddiv ((hasDerivAt_const x (4 : ℝ))).neg (hasDerivAt_const x (27 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 3))).congr_deriv
  norm_num <;> ring

theorem exercise170Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1*(-1205/756))+(2*(127/252))*u+(3*(-4/27))*u^2) ((2*(127/252))+(6*(-4/27))*x) (x) := by
  apply (dadd (dadd (dmul (hasDerivAt_const x (1 : ℝ)) (ddiv ((hasDerivAt_const x (1205 : ℝ))).neg (hasDerivAt_const x (756 : ℝ)) (by norm_num))) (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (ddiv (hasDerivAt_const x (127 : ℝ)) (hasDerivAt_const x (252 : ℝ)) (by norm_num))) (hasDerivAt_id' x))) (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (ddiv ((hasDerivAt_const x (4 : ℝ))).neg (hasDerivAt_const x (27 : ℝ)) (by norm_num))) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

/-- The London line gives constant growth, whereas the parabola
predicts an increasing annual increment. The quadratic sensor model
gives constant negative acceleration. The cubic model changes its
acceleration sign between 0 and 5 seconds and thus conflicts with
uniform gravitational acceleration. -/
theorem exercise170Comparison :
    (2 : ℝ)*(10081/26400000) > 0 ∧ (2 : ℝ)*(-17/28) < 0 ∧
    (2 : ℝ)*(127/252)+6*(-4/27)*0 > 0 ∧
    (2 : ℝ)*(127/252)+6*(-4/27)*5 < 0 := by norm_num


/-! ### Exercises 171–174. Holling response curves

The horizontal coordinate is nonnegative prey abundance. The parameter
n is the half-saturation abundance in types II and III. -/

def typeI (a x : ℝ) := a*x
def typeII (a n x : ℝ) := a*x/(n+x)
def typeIII (a n x : ℝ) := a*x^2/(n^2+x^2)

theorem exercise171 (a x : ℝ) :
    HasDerivAt (fun u : ℝ => a*u) (a) (x) := by
  apply (dmul (hasDerivAt_const x (a : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem exercise171Second (a x : ℝ) :
    HasDerivAt (fun u : ℝ => a) (0) (x) := by
  apply (hasDerivAt_const x (a : ℝ)).congr_deriv
  norm_num <;> ring

theorem exercise172 (a n x : ℝ) (hn : 0 < n) (hx : 0 ≤ x) :
    HasDerivAt (fun u : ℝ => a*u/(n+u)) (a*n/(n+x)^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (a : ℝ)) (hasDerivAt_id' x)) (dadd (hasDerivAt_const x (n : ℝ)) (hasDerivAt_id' x)) (by positivity)).congr_deriv
  norm_num <;> ring

theorem exercise172Second (a n x : ℝ) (hn : 0 < n) (hx : 0 ≤ x) :
    HasDerivAt (fun u : ℝ => a*n/(n+u)^2) (-2*a*n/(n+x)^3) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (a : ℝ)) (hasDerivAt_const x (n : ℝ))) (dpow (dadd (hasDerivAt_const x (n : ℝ)) (hasDerivAt_id' x)) 2) (by positivity)).congr_deriv
  have h : 0 < n+x := by positivity
  norm_num <;> field_simp <;> ring

theorem exercise173 (a n x : ℝ) (hn : 0 < n) :
    HasDerivAt (fun u : ℝ => a*u^2/(n^2+u^2)) (2*a*n^2*x/(n^2+x^2)^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (a : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dadd (dpow (hasDerivAt_const x (n : ℝ)) 2) (dpow (hasDerivAt_id' x) 2)) (by positivity)).congr_deriv
  norm_num <;> ring

theorem exercise173Second (a n x : ℝ) (hn : 0 < n) :
    HasDerivAt (fun u : ℝ => 2*a*n^2*u/(n^2+u^2)^2) (2*a*n^2*(n^2-3*x^2)/(n^2+x^2)^3) (x) := by
  apply (ddiv (dmul (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_const x (a : ℝ))) (dpow (hasDerivAt_const x (n : ℝ)) 2)) (hasDerivAt_id' x)) (dpow (dadd (dpow (hasDerivAt_const x (n : ℝ)) 2) (dpow (hasDerivAt_id' x) 2)) 2) (by positivity)).congr_deriv
  have h : 0 < n^2+x^2 := by positivity
  norm_num <;> field_simp <;> ring

/-- The linear response has no finite consumption cap. -/
theorem exercise171Unbounded (a M : ℝ) (ha : 0 < a) (hm : 0 ≤ M) :
    ∃ x : ℝ, 0 ≤ x ∧ M < typeI a x := by
  refine ⟨(M+1)/a, by positivity, ?_⟩
  rw [typeI, mul_div_cancel₀ _ ha.ne']
  linarith

theorem exercise172Half (a n : ℝ) (hn : 0 < n) :
    typeII a n n = a/2 ∧ typeIII a n n = a/2 := by
  unfold typeII typeIII
  constructor <;> field_simp <;> ring

/-- Types II and III remain below the positive cap. Type II has
diminishing marginal response throughout the physical domain. -/
theorem exercise172Shape (a n x : ℝ) (ha : 0 < a) (hn : 0 < n) (hx : 0 ≤ x) :
    typeII a n x < a ∧ typeIII a n x < a ∧
    0 < a*n/(n+x)^2 ∧ -2*a*n/(n+x)^3 < 0 := by
  unfold typeII typeIII
  refine ⟨?_, ?_, by positivity, ?_⟩
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos ha hn]
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos ha (sq_pos_of_pos hn)]
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos ha hn]

/-- Type III starts flat and changes from increasing to decreasing
marginal response at x² = n²/3, unlike type II. -/
theorem exercise173Shape (a n x : ℝ) (ha : 0 < a) (hn : 0 < n) :
    2*a*n^2*0/(n^2+0^2)^2 = 0 ∧
    (0 < 2*a*n^2*(n^2-3*x^2)/(n^2+x^2)^3 ↔ 3*x^2 < n^2) := by
  constructor
  · ring
  · rw [div_pos_iff_of_pos_right (by positivity),
        mul_pos_iff_of_pos_left (by positivity : 0 < 2*a*n^2), sub_pos]

theorem exercise173Graphs (x : ℝ) :
    typeI 0.5 x = x/2 ∧ typeII 0.5 5 x = 0.5*x/(5+x) ∧
    typeIII 0.5 5 x = 0.5*x^2/(25+x^2) := by
  unfold typeI typeII typeIII
  norm_num <;> ring

/-- Table 3.5. Abundances in thousands of hares and hundreds of lynx.
This score compares ordinates at all four supplied data points. -/
def lynxLoss (f : ℝ → ℝ) :=
  (f 20-10)^2+(f 55-15)^2+(f 65-55)^2+(f 95-60)^2

/-- Best through-origin linear fit by completing the square. -/
theorem exercise174Linear (a : ℝ) :
    lynxLoss (typeI (412/667)) ≤ lynxLoss (typeI a) := by
  have e : lynxLoss (typeI a) =
      lynxLoss (typeI (412/667))+16675*(a-412/667)^2 := by
    unfold lynxLoss typeI
    ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- All responses with decreasing output per unit prey at the sampled
points have at least the residual sum of the best type I fit. The proof
uses the signs of the four linear residuals and their orthogonality to x. -/
theorem decreasingRatioBound (f : ℝ → ℝ) (q : ℝ)
    (h20 : q*20 ≤ f 20) (h55 : q*55 ≤ f 55)
    (h65 : f 65 ≤ q*65) (h95 : f 95 ≤ q*95) :
    lynxLoss (typeI (412/667)) ≤ lynxLoss f := by
  unfold lynxLoss typeI
  linarith [sq_nonneg (f 20-412/667*20), sq_nonneg (f 55-412/667*55),
    sq_nonneg (f 65-412/667*65), sq_nonneg (f 95-412/667*95)]

theorem exercise174Saturating (a n : ℝ) (ha : 0 < a) (hn : 0 < n) :
    lynxLoss (typeI (412/667)) ≤ lynxLoss (typeII a n) := by
  apply decreasingRatioBound _ (a/(n+55))
  all_goals unfold typeII
  all_goals field_simp <;> nlinarith

/-- The candidate cap is 125 hundreds of lynx, with half-response
at 95 thousand hares. It beats every positive type I and II fit by
squared error. No uniqueness claim is made for the type III parameters. -/
theorem exercise174 (a n : ℝ) (ha : 0 < a) (hn : 0 < n) :
    typeIII 125 95 95 = 62.5 ∧
    lynxLoss (typeIII 125 95) < lynxLoss (typeI a) ∧
    lynxLoss (typeIII 125 95) < lynxLoss (typeII a n) := by
  have h : lynxLoss (typeIII 125 95) < lynxLoss (typeI (412/667)) := by
    norm_num [lynxLoss,typeIII,typeI]
  exact ⟨by norm_num [typeIII], h.trans_le (exercise174Linear a),
    h.trans_le (exercise174Saturating a n ha hn)⟩

end PhysicsDegree.Derivatives.Rules
end
