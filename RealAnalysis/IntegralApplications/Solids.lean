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
namespace PhysicsDegree.IntegralApplications.Solids

/-! ## Shells, arc length and surfaces of revolution
OpenStax Calculus Volume 1, §§6.3–6.4, chapter PDF pp. 34–62.
Coordinates are measured in the stated linear units. Radius and height are
nonnegative on the physical intervals. Shells and washers use separate
integral definitions so their agreement can be checked.
-/

open Set MeasureTheory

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



end Rules

theorem primitive (F f : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt F (f x) x) (a b : ℝ) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hf.intervalIntegrable a b)

theorem evaluate (F f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hi : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) :
    (∫ t in a..b, f t) = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
  rw [← uIcc_of_le hab] at hi
  exact hi.intervalIntegrable

theorem splitIntegral (f : ℝ → ℝ) (hf : Continuous f) (a c b : ℝ) :
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + ∫ x in c..b, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

def shells (r h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2*π*(∫ x in a..b, r x*h x)

def washers (outer inner : ℝ → ℝ) (a b : ℝ) : ℝ :=
  π*(∫ x in a..b, (outer x)^2-(inner x)^2)

/-- A finite annulus has exactly the volume of a plate whose length is the
circumference at the midpoint. The offset k permits a shifted axis. -/
theorem annulus (x y k h : ℝ) :
    π*h*((y+k)^2-(x+k)^2) = 2*π*((x+y)/2+k)*h*(y-x) := by ring

/-- On each cylindrical slice compare the exact volume with a sample radius. -/
theorem shellError (x y k h t : ℝ) :
    π*h*((y+k)^2-(x+k)^2)-2*π*(t+k)*h*(y-x) =
      π*h*(x+y-2*t)*(y-x) := by ring

theorem shellIntegral (r h : ℝ → ℝ) (a b : ℝ) :
    shells r h a b = ∫ x in a..b, 2*π*(r x*h x) := by
  rw [shells,intervalIntegral.integral_const_mul]

theorem shellReduction (r h f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (he : ∀ x ∈ Ioo a b, r x*h x = f x) :
    shells r h a b = 2*π*(∫ x in a..b, f x) := by
  rw [shells,intervalIntegral.integral_congr_Ioo_of_le hab
    (show EqOn (fun x => r x*h x) f (Ioo a b) from he)]

theorem shellPrimitive (r h F : ℝ → ℝ) (a b : ℝ) (hc : Continuous (fun x => r x*h x))
    (hd : ∀ x, HasDerivAt F (r x*h x) x) :
    shells r h a b = 2*π*(F b-F a) := by
  rw [shells,primitive F _ hc hd]

theorem washerPrimitive (R r F : ℝ → ℝ) (a b : ℝ)
    (hc : Continuous (fun x => (R x)^2-(r x)^2))
    (hd : ∀ x, HasDerivAt F ((R x)^2-(r x)^2) x) :
    washers R r a b = π*(F b-F a) := by
  rw [washers,primitive F _ hc hd]

/-- Shells versus disks. Smooth inverse profiles are sufficient. An antiderivative
of the squared inverse composed with f cancels the f' term in the product rule. -/
theorem exercise164 (f g : ℝ → ℝ) (b : ℝ) (hf : Differentiable ℝ f)
    (hg : Continuous g) (h₀ : f 0 = b) (h₁ : f 1 = 0)
    (hinv : ∀ x ∈ Icc (0:ℝ) 1, g (f x) = x) :
    shells (fun x => x) f 0 1 = washers g (fun _ => 0) 0 b := by
  let G := fun y : ℝ => ∫ t in (0:ℝ)..y, (g t)^2
  have hc : Continuous (fun t => (g t)^2) := by fun_prop
  have hd (y : ℝ) : HasDerivAt G ((g y)^2) y :=
    (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have he : (∫ x in (0:ℝ)..1, x*f x) =
      (1^2*f 1-G (f 1))/2 - (0^2*f 0-G (f 0))/2 := by
    apply evaluate (fun x => (x^2*f x-G (f x))/2) (fun x => x*f x) 0 1
      (by norm_num) (by have := hf.continuous; fun_prop) (by have := hf.continuous; fun_prop)
    intro x hx
    have d := (hf x).hasDerivAt
    apply (ddiv (dsub (dmul (dpow (hasDerivAt_id' x) 2) d) ((hd (f x)).comp x d))
      (hasDerivAt_const x (2:ℝ)) (by norm_num)).congr_deriv
    rw [hinv x ⟨hx.1.le,hx.2.le⟩]
    norm_num <;> ring
  rw [shells,washers,he,h₀,h₁]
  simp only [G,intervalIntegral.integral_same,zero_pow (by decide : 2 ≠ 0),sub_zero]
  ring


/-! ### Polynomial shells and washers. The integration variable represents
the coordinate perpendicular to the rotation axis in a shell integral and the
coordinate along the axis in a washer integral. -/

theorem checkpoint12Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4/4) ((x)*(x^2)) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem checkpoint12 :
    shells (fun x => x) (fun x => x^2) (1) (2) = 15*π/2 := by
  rw [shellPrimitive (fun x => x) (fun x => x^2) (fun u => u^4/4) (1) (2) (by fun_prop) (checkpoint12Primitive )]
  ring

theorem example13Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3/3-u^4/4) ((x)*(2*x-x^2)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem example13 :
    shells (fun x => x) (fun x => 2*x-x^2) (0) (2) = 8*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => 2*x-x^2) (fun u => 2*u^3/3-u^4/4) (0) (2) (by fun_prop) (example13Primitive )]
  ring

theorem checkpoint13Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-u^4/4) ((x)*(3*x-x^2)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 3) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem checkpoint13 :
    shells (fun x => x) (fun x => 3*x-x^2) (0) (2) = 8*π := by
  rw [shellPrimitive (fun x => x) (fun x => 3*x-x^2) (fun u => u^3-u^4/4) (0) (2) (by fun_prop) (checkpoint13Primitive )]
  ring

theorem example15Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3+u^2/2) ((x+1)*(x)) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem example15 :
    shells (fun x => x+1) (fun x => x) (1) (2) = 23*π/3 := by
  rw [shellPrimitive (fun x => x+1) (fun x => x) (fun u => u^3/3+u^2/2) (1) (2) (by fun_prop) (example15Primitive )]
  ring

theorem checkpoint15Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4/4+2*u^3/3) ((x+2)*(x^2)) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem checkpoint15 :
    shells (fun x => x+2) (fun x => x^2) (0) (1) = 11*π/6 := by
  rw [shellPrimitive (fun x => x+2) (fun x => x^2) (fun u => u^4/4+2*u^3/3) (0) (1) (by fun_prop) (checkpoint15Primitive )]
  ring

theorem checkpoint16Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-u^4/4) ((x)*(x-x^2)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem checkpoint16 :
    shells (fun x => x) (fun x => x-x^2) (0) (1) = π/6 := by
  rw [shellPrimitive (fun x => x) (fun x => x-x^2) (fun u => u^3/3-u^4/4) (0) (1) (by fun_prop) (checkpoint16Primitive )]
  ring

theorem example17Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2-2*u^3/3) ((x)*((2-x)-x)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 2) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem example17 :
    shells (fun x => x) (fun x => (2-x)-x) (0) (1) = 2*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => (2-x)-x) (fun u => u^2-2*u^3/3) (0) (1) (by fun_prop) (example17Primitive )]
  ring

theorem example17BPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 16*u^3/3-2*u^4+u^5/5) ((4*x-x^2)^2-(0)^2) (x) := by
  apply (dadd (dsub (ddiv (dmul (hasDerivAt_const x (16 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 4))) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem example17B :
    washers (fun x => 4*x-x^2) (fun x => 0) (0) (4) = 512*π/15 := by
  rw [washerPrimitive (fun x => 4*x-x^2) (fun x => 0) (fun u => 16*u^3/3-2*u^4+u^5/5) (0) (4) (by fun_prop) (example17BPrimitive )]
  ring

theorem checkpoint17Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u-4*u^3/3) ((2-x^2)^2-(x^2)^2) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem checkpoint17 :
    washers (fun x => 2-x^2) (fun x => x^2) (-1) (1) = 16*π/3 := by
  rw [washerPrimitive (fun x => 2-x^2) (fun x => x^2) (fun u => 4*u-4*u^3/3) (-1) (1) (by fun_prop) (checkpoint17Primitive )]
  ring

theorem exercise114Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2/2-u^3) ((x)*(3-3*x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> ring

theorem exercise114 :
    shells (fun x => x) (fun x => 3-3*x) (0) (1) = π := by
  rw [shellPrimitive (fun x => x) (fun x => 3-3*x) (fun u => 3*u^2/2-u^3) (0) (1) (by fun_prop) (exercise114Primitive )]
  ring

theorem exercise114WashersPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/27) ((x/3)^2-(0)^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (27 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise114Washers :
    washers (fun x => x/3) (fun x => 0) (0) (3) = π := by
  rw [washerPrimitive (fun x => x/3) (fun x => 0) (fun u => u^3/27) (0) (3) (by fun_prop) (exercise114WashersPrimitive )]
  ring

theorem exercise115Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3) ((x)*(3*x)) (x) := by
  apply (dpow (hasDerivAt_id' x) 3).congr_deriv
  norm_num <;> ring

theorem exercise115 :
    shells (fun x => x) (fun x => 3*x) (0) (3) = 54*π := by
  rw [shellPrimitive (fun x => x) (fun x => 3*x) (fun u => u^3) (0) (3) (by fun_prop) (exercise115Primitive )]
  ring

theorem exercise115WashersPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 9*u-u^3/27) ((3)^2-(x/3)^2) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x)) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (27 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise115Washers :
    washers (fun x => 3) (fun x => x/3) (0) (9) = 54*π := by
  rw [washerPrimitive (fun x => 3) (fun x => x/3) (fun u => 9*u-u^3/27) (0) (9) (by fun_prop) (exercise115WashersPrimitive )]
  ring

theorem exercise116Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/9) ((x)*(x/3)) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (9 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise116 :
    shells (fun x => x) (fun x => x/3) (0) (3) = 6*π := by
  rw [shellPrimitive (fun x => x) (fun x => x/3) (fun u => u^3/9) (0) (3) (by fun_prop) (exercise116Primitive )]
  ring

theorem exercise116WashersPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 9*u-3*u^3) ((3)^2-(3*x)^2) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x)) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3))).congr_deriv
  norm_num <;> ring

theorem exercise116Washers :
    washers (fun x => 3) (fun x => 3*x) (0) (1) = 6*π := by
  rw [washerPrimitive (fun x => 3) (fun x => 3*x) (fun u => 9*u-3*u^3) (0) (1) (by fun_prop) (exercise116WashersPrimitive )]
  ring

theorem exercise117Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2/2-u^3/9) ((x)*(3-x/3)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (9 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise117 :
    shells (fun x => x) (fun x => 3-x/3) (0) (9) = 81*π := by
  rw [shellPrimitive (fun x => x) (fun x => 3-x/3) (fun u => 3*u^2/2-u^3/9) (0) (9) (by fun_prop) (exercise117Primitive )]
  ring

theorem exercise117WashersPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^3) ((3*x)^2-(0)^2) (x) := by
  apply (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> ring

theorem exercise117Washers :
    washers (fun x => 3*x) (fun x => 0) (0) (3) = 81*π := by
  rw [washerPrimitive (fun x => 3*x) (fun x => 0) (fun u => 3*u^3) (0) (3) (by fun_prop) (exercise117WashersPrimitive )]
  ring

theorem exercise118Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5/5) ((x)*(2*x^3)) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise118 :
    shells (fun x => x) (fun x => 2*x^3) (0) (2) = 128*π/5 := by
  rw [shellPrimitive (fun x => x) (fun x => 2*x^3) (fun u => 2*u^5/5) (0) (2) (by fun_prop) (exercise118Primitive )]
  ring

theorem exercise119WashersPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^7/7) ((2*x^3)^2-(0)^2) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 7)) (hasDerivAt_const x (7 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise119Washers :
    washers (fun x => 2*x^3) (fun x => 0) (0) (2) = 512*π/7 := by
  rw [washerPrimitive (fun x => 2*x^3) (fun x => 0) (fun u => 4*u^7/7) (0) (2) (by fun_prop) (exercise119WashersPrimitive )]
  ring

theorem exercise120Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2-u^4/4) ((x)*(1-x^2)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise120 :
    shells (fun x => x) (fun x => 1-x^2) (0) (1) = π/2 := by
  rw [shellPrimitive (fun x => x) (fun x => 1-x^2) (fun u => u^2/2-u^4/4) (0) (1) (by fun_prop) (exercise120Primitive )]
  ring

theorem exercise121Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5) ((x)*(5*x^3)) (x) := by
  apply (dpow (hasDerivAt_id' x) 5).congr_deriv
  norm_num <;> ring

theorem exercise121 :
    shells (fun x => x) (fun x => 5*x^3) (0) (1) = 2*π := by
  rw [shellPrimitive (fun x => x) (fun x => 5*x^3) (fun u => u^5) (0) (1) (by fun_prop) (exercise121Primitive )]
  ring

theorem exercise128Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1+u^2)^4/8) ((x)*((1+x^2)^3)) (x) := by
  apply (ddiv (dpow (dadd (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) 4) (hasDerivAt_const x (8 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise128 :
    shells (fun x => x) (fun x => (1+x^2)^3) (0) (1) = 15*π/4 := by
  rw [shellPrimitive (fun x => x) (fun x => (1+x^2)^3) (fun u => (1+u^2)^4/8) (0) (1) (by fun_prop) (exercise128Primitive )]
  ring

theorem exercise129Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5-u^6/3) ((x)*(5*x^3-2*x^4)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 5) (ddiv (dpow (hasDerivAt_id' x) 6) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise129 :
    shells (fun x => x) (fun x => 5*x^3-2*x^4) (0) (2) = 64*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => 5*x^3-2*x^4) (fun u => u^5-u^6/3) (0) (2) (by fun_prop) (exercise129Primitive )]
  ring

theorem exercise137PositivePrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4-u^5/5) ((x)*(4*x^2-x^3)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 4) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise137Positive :
    shells (fun x => x) (fun x => 4*x^2-x^3) (0) (2) = 96*π/5 := by
  rw [shellPrimitive (fun x => x) (fun x => 4*x^2-x^3) (fun u => u^4-u^5/5) (0) (2) (by fun_prop) (exercise137PositivePrimitive )]
  ring

theorem exercise140Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2/2-u^3/3) ((x)*(3-x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise140 :
    shells (fun x => x) (fun x => 3-x) (0) (2) = 20*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => 3-x) (fun u => 3*u^2/2-u^3/3) (0) (2) (by fun_prop) (exercise140Primitive )]
  ring

theorem exercise141Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^2-u^5/5) ((x)*(8-x^3)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise141 :
    shells (fun x => x) (fun x => 8-x^3) (0) (2) = 96*π/5 := by
  rw [shellPrimitive (fun x => x) (fun x => 8-x^3) (fun u => 4*u^2-u^5/5) (0) (2) (by fun_prop) (exercise141Primitive )]
  ring

theorem exercise142Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-u^4/4) ((x)*(x-x^2)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise142 :
    shells (fun x => x) (fun x => x-x^2) (0) (1) = π/6 := by
  rw [shellPrimitive (fun x => x) (fun x => x-x^2) (fun u => u^3/3-u^4/4) (0) (1) (by fun_prop) (exercise142Primitive )]
  ring

theorem exercise148Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2-u^3+u^4/4) ((2-x)*(x-x^2)) (x) := by
  apply (dadd (dsub (dpow (hasDerivAt_id' x) 2) (dpow (hasDerivAt_id' x) 3)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise148 :
    shells (fun x => 2-x) (fun x => x-x^2) (0) (1) = π/2 := by
  rw [shellPrimitive (fun x => 2-x) (fun x => x-x^2) (fun u => u^2-u^3+u^4/4) (0) (1) (by fun_prop) (exercise148Primitive )]
  ring

theorem exercise150Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^3/3-u^4/4) ((x)*(4*x-x^2)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise150 :
    shells (fun x => x) (fun x => 4*x-x^2) (0) (4) = 128*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => 4*x-x^2) (fun u => 4*u^3/3-u^4/4) (0) (4) (by fun_prop) (exercise150Primitive )]
  ring

theorem exercise152Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4/4-2*u^3/3) ((x)*(x^2-2*x)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise152 :
    shells (fun x => x) (fun x => x^2-2*x) (2) (4) = 136*π/3 := by
  rw [shellPrimitive (fun x => x) (fun x => x^2-2*x) (fun u => u^4/4-2*u^3/3) (2) (4) (by fun_prop) (exercise152Primitive )]
  ring

theorem exercise153Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5/5-u^4+4*u^3/3) ((x^2-2*x)^2-(0)^2) (x) := by
  apply (dadd (dsub (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 4)) (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise153 :
    washers (fun x => x^2-2*x) (fun x => 0) (2) (4) = 496*π/15 := by
  rw [washerPrimitive (fun x => x^2-2*x) (fun x => 0) (fun u => u^5/5-u^4+4*u^3/3) (2) (4) (by fun_prop) (exercise153Primitive )]
  ring

theorem exercise154Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 9*u^7/7-3*u^4+4*u-u^3/3) ((3*x^3-2)^2-(x)^2) (x) := by
  apply (dsub (dadd (dsub (ddiv (dmul (hasDerivAt_const x (9 : ℝ)) (dpow (hasDerivAt_id' x) 7)) (hasDerivAt_const x (7 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 4))) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise154 :
    washers (fun x => 3*x^3-2) (fun x => x) (1) (2) = 2519*π/21 := by
  rw [washerPrimitive (fun x => 3*x^3-2) (fun x => x) (fun u => 9*u^7/7-3*u^4+4*u-u^3/3) (1) (2) (by fun_prop) (exercise154Primitive )]
  ring

theorem exercise155Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^5/5-u^2-u^3/3) ((x)*(3*x^3-2-x)) (x) := by
  apply (dsub (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2)) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise155 :
    shells (fun x => x) (fun x => 3*x^3-2-x) (1) (2) = 398*π/15 := by
  rw [shellPrimitive (fun x => x) (fun x => 3*x^3-2-x) (fun u => 3*u^5/5-u^2-u^3/3) (1) (2) (by fun_prop) (exercise155Primitive )]
  ring

theorem exercise161Primitive (r h x : ℝ) :
    HasDerivAt (fun u : ℝ => h*u^2/2) ((x)*(h)) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (h : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise161 (r h : ℝ) :
    shells (fun x => x) (fun x => h) (0) (r) = π*r^2*h := by
  rw [shellPrimitive (fun x => x) (fun x => h) (fun u => h*u^2/2) (0) (r) (by fun_prop) (exercise161Primitive r h)]
  ring

theorem exercise163BasePrimitive (a x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2) ((x)*(1)) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise163Base (a : ℝ) :
    shells (fun x => x) (fun x => 1) (0) (a) = π*a^2 := by
  rw [shellPrimitive (fun x => x) (fun x => 1) (fun u => u^2/2) (0) (a) (by fun_prop) (exercise163BasePrimitive a)]
  ring


/-! ### Horizontal slices, inverse profiles and removable singularities -/

/-- Change variables along an increasing parametrization. The change-of-variables
theorem permits an integrand singular at a single endpoint. -/
theorem reparametrize (p d g : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hc : Continuous p) (hd : ∀ x ∈ Ioo a b, HasDerivAt p (d x) x)
    (hp : ∀ x ∈ Ioo a b, 0 ≤ d x) :
    (∫ y in p a..p b, g y) = ∫ x in a..b, g (p x)*d x := by
  symm
  apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := p) (f' := d) (g := g) hc.continuousOn
  · rw [min_eq_left h,max_eq_right h]
    exact hd
  · rw [min_eq_left h,max_eq_right h]
    exact hp

theorem cubeIntegral (g : ℝ → ℝ) :
    (∫ y in (0:ℝ)..16, g y) = ∫ x in (0:ℝ)..2, g (2*x^3)*(6*x^2) := by
  have hd (x : ℝ) : HasDerivAt (fun t => 2*t^3) (6*x^2) x := by
    apply (dmul (hasDerivAt_const x (2:ℝ)) (dpow (hasDerivAt_id' x) 3)).congr_deriv
    norm_num <;> ring
  have he := reparametrize (fun x => 2*x^3) (fun x => 6*x^2) g 0 2
    (by norm_num) (by fun_prop) (fun x _ => hd x) (by intro x _; positivity)
  norm_num at he
  exact he

def cubicInverse (y : ℝ) : ℝ := (y/2)^((1:ℝ)/3)

theorem cubicInverseSpec (x : ℝ) (h : 0 ≤ x) : cubicInverse (2*x^3) = x := by
  rw [cubicInverse,show 2*x^3/2 = x^3 by ring,
    ← Real.rpow_natCast_mul h,show ((3:ℕ):ℝ)*((1:ℝ)/3) = 1 by norm_num,Real.rpow_one]

theorem squareIntegral (g : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y in (a^2)..(b^2), g y) = ∫ x in a..b, g (x^2)*(2*x) := by
  refine reparametrize (fun x => x^2) (fun x => 2*x) g a b hab (by fun_prop) ?_ ?_
  · intro x _
    apply (dpow (hasDerivAt_id' x) 2).congr_deriv
    norm_num
  · intro x hx
    exact mul_nonneg (by norm_num) (ha.trans hx.1.le)

theorem squareShell (r h : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    shells r (fun x => h (Real.sqrt x)) (a^2) (b^2) =
      2*π*(∫ x in a..b, r (x^2)*h x*(2*x)) := by
  rw [shells,squareIntegral _ a b ha hab]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  rw [Real.sqrt_sq (ha.trans hx.1.le)]

theorem exercise118IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 8*u^3-6*u^5/5) ((2^2-x^2)*(6*x^2)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (8 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (ddiv (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise118Integral :
    (∫ t in (0)..(2), (2^2-t^2)*(6*t^2)) = 128/5 := by
  rw [primitive (fun u => 8*u^3-6*u^5/5) (fun t => (2^2-t^2)*(6*t^2)) (by fun_prop) (exercise118IntegralPrimitive ) (0) (2)]
  norm_num <;> ring

theorem exercise119IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^6-12*u^7/7) (2*x^3*(2-x)*(6*x^2)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 6)) (ddiv (dmul (hasDerivAt_const x (12 : ℝ)) (dpow (hasDerivAt_id' x) 7)) (hasDerivAt_const x (7 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise119Integral :
    (∫ t in (0)..(2), 2*t^3*(2-t)*(6*t^2)) = 256/7 := by
  rw [primitive (fun u => 4*u^6-12*u^7/7) (fun t => 2*t^3*(2-t)*(6*t^2)) (by fun_prop) (exercise119IntegralPrimitive ) (0) (2)]
  norm_num <;> ring

theorem example14IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^5/5) (x^2*(2*x)*(2*x)) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem example14Integral :
    (∫ t in (0)..(2), t^2*(2*t)*(2*t)) = 128/5 := by
  rw [primitive (fun u => 4*u^5/5) (fun t => t^2*(2*t)*(2*t)) (by fun_prop) (example14IntegralPrimitive ) (0) (2)]
  norm_num <;> ring

theorem exercise127IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5/5) (x^2*x*(2*x)) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise127Integral :
    (∫ t in (0)..(1), t^2*t*(2*t)) = 2/5 := by
  rw [primitive (fun u => 2*u^5/5) (fun t => t^2*t*(2*t)) (by fun_prop) (exercise127IntegralPrimitive ) (0) (1)]
  norm_num <;> ring

theorem exercise131IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4-2*u^5/5) (x^2*(2-x)*(2*x)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 4) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise131Integral :
    (∫ t in (0)..(2), t^2*(2-t)*(2*t)) = 16/5 := by
  rw [primitive (fun u => u^4-2*u^5/5) (fun t => t^2*(2-t)*(2*t)) (by fun_prop) (exercise131IntegralPrimitive ) (0) (2)]
  norm_num <;> ring

theorem exercise143IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^3/3-2*u^5/5) ((2-x^2)*x*(2*x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise143Integral :
    (∫ t in (0)..(1), (2-t^2)*t*(2*t)) = 14/15 := by
  rw [primitive (fun u => 4*u^3/3-2*u^5/5) (fun t => (2-t^2)*t*(2*t)) (by fun_prop) (exercise143IntegralPrimitive ) (0) (1)]
  norm_num <;> ring

theorem exercise145IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5/5-u^8/4) (x^2*(x-x^4)*(2*x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 8) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise145Integral :
    (∫ t in (0)..(1), t^2*(t-t^4)*(2*t)) = 3/20 := by
  rw [primitive (fun u => 2*u^5/5-u^8/4) (fun t => t^2*(t-t^4)*(2*t)) (by fun_prop) (exercise145IntegralPrimitive ) (0) (1)]
  norm_num <;> ring

theorem exercise146IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^3/3-2*u^5/5-2*u^6/3+u^8/4) ((2-x^2)*(x-x^4)*(2*x)) (x) := by
  apply (dadd (dsub (dsub (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 6)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))) (ddiv (dpow (hasDerivAt_id' x) 8) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise146Integral :
    (∫ t in (0)..(1), (2-t^2)*(t-t^4)*(2*t)) = 31/60 := by
  rw [primitive (fun u => 4*u^3/3-2*u^5/5-2*u^6/3+u^8/4) (fun t => (2-t^2)*(t-t^4)*(2*t)) (by fun_prop) (exercise146IntegralPrimitive ) (0) (1)]
  norm_num <;> ring

theorem exercise157IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u^5/5-u^4/2) (x^2*(2*x-1)*(2*x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise157Integral (a b : ℝ) :
    (∫ t in a..b, t^2*(2*t-1)*(2*t)) = (4*b^5/5-b^4/2) - (4*a^5/5-a^4/2) :=
  primitive (fun u => 4*u^5/5-u^4/2) (fun t => t^2*(2*t-1)*(2*t)) (by fun_prop) (exercise157IntegralPrimitive ) a b

theorem example16IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^5/5-u^2) ((x^2*x-1)*(2*x)) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 5)) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem example16Integral :
    (∫ t in (1)..(2), (t^2*t-1)*(2*t)) = 47/5 := by
  rw [primitive (fun u => 2*u^5/5-u^2) (fun t => (t^2*t-1)*(2*t)) (by fun_prop) (example16IntegralPrimitive ) (1) (2)]
  norm_num <;> ring

theorem exercise147IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5/5-u) (x^4-1) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem exercise147Integral :
    (∫ t in (1)..(2), t^4-1) = 26/5 := by
  rw [primitive (fun u => u^5/5-u) (fun t => t^4-1) (by fun_prop) (exercise147IntegralPrimitive ) (1) (2)]
  norm_num <;> ring

theorem exercise118Washers :
    washers (fun _ => 2) cubicInverse 0 16 = 128*π/5 := by
  have he : (∫ x in (0:ℝ)..2, (2^2-(cubicInverse (2*x^3))^2)*(6*x^2)) = 128/5 := by
    rw [← exercise118Integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [cubicInverseSpec x hx.1.le]
  rw [washers,cubeIntegral,he]
  ring

theorem exercise119 : shells (fun x => x) (fun x => 2-cubicInverse x) 0 16 = 512*π/7 := by
  have he : (∫ x in (0:ℝ)..2, 2*x^3*(2-cubicInverse (2*x^3))*(6*x^2)) = 256/7 := by
    rw [← exercise119Integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [cubicInverseSpec x hx.1.le]
  rw [shells,cubeIntegral,he]
  ring

theorem example14 : shells (fun x => x) (fun x => 2*Real.sqrt x) 0 4 = 256*π/5 := by
  have he := squareShell (fun x => x) (fun x => 2*x) 0 2 (by norm_num) (by norm_num)
  rw [example14Integral] at he
  norm_num at he
  rw [he]
  ring

theorem exercise127 : shells (fun x => x) Real.sqrt 0 1 = 4*π/5 := by
  have he := squareShell (fun x => x) (fun x => x) 0 1 (by norm_num) (by norm_num)
  rw [exercise127Integral] at he
  norm_num at he
  rw [he]
  ring

theorem exercise131 : shells (fun x => x) (fun x => 2-Real.sqrt x) 0 4 = 32*π/5 := by
  have he := squareShell (fun x => x) (fun x => 2-x) 0 2 (by norm_num) (by norm_num)
  rw [exercise131Integral] at he
  norm_num at he
  rw [he]
  ring

theorem exercise143 : shells (fun x => 2-x) Real.sqrt 0 1 = 28*π/15 := by
  have he := squareShell (fun x => 2-x) (fun x => x) 0 1 (by norm_num) (by norm_num)
  rw [exercise143Integral] at he
  norm_num at he
  rw [he]
  ring

theorem exercise145 : shells (fun x => x) (fun x => Real.sqrt x-x^2) 0 1 = 3*π/10 := by
  have he : (∫ t in (0:ℝ)..1, t*(Real.sqrt t-t^2)) = 3/20 := by
    have hu := squareIntegral (fun t => t*(Real.sqrt t-t^2)) 0 1 (by norm_num) (by norm_num)
    rw [zero_pow (by decide : 2 ≠ 0),one_pow] at hu
    rw [hu,← exercise145Integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [Real.sqrt_sq hx.1.le]
    ring
  rw [shells,he]
  ring

theorem exercise146 : shells (fun x => 2-x) (fun x => Real.sqrt x-x^2) 0 1 = 31*π/30 := by
  have he : (∫ t in (0:ℝ)..1, (2-t)*(Real.sqrt t-t^2)) = 31/60 := by
    have hu := squareIntegral (fun t => (2-t)*(Real.sqrt t-t^2)) 0 1 (by norm_num) (by norm_num)
    rw [zero_pow (by decide : 2 ≠ 0),one_pow] at hu
    rw [hu,← exercise146Integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [Real.sqrt_sq hx.1.le]
    ring
  rw [shells,he]
  ring

theorem exercise157 :
    shells (fun x => x) (fun x => 2*Real.sqrt x-1) (1/4) 2 =
      2*π*(16*Real.sqrt 2/5-2+1/160) := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he := squareShell (fun x => x) (fun x => 2*x-1) (1/2) (Real.sqrt 2)
    (by norm_num) (by nlinarith [Real.sqrt_nonneg 2])
  rw [exercise157Integral,hr,show ((1:ℝ)/2)^2 = 1/4 by norm_num] at he
  rw [he,show Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2)^2 * Real.sqrt 2 by ring,
    show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2)^2 by ring,hr]
  ring


theorem cancelShell (r : ℝ → ℝ) (k a b : ℝ) (hab : a ≤ b)
    (hn : ∀ x ∈ Ioo a b, r x ≠ 0) :
    shells r (fun x => k/r x) a b = 2*π*((b-a)*k) := by
  rw [shellReduction r _ (fun _ => k) a b hab (fun x hx => mul_div_cancel₀ k (hn x hx)),
    intervalIntegral.integral_const,smul_eq_mul]

theorem example12 : shells (fun x => x) (fun x => 1/x) 1 3 = 4*π := by
  rw [cancelShell (fun x => x) 1 1 3 (by norm_num) (by intro x hx; linarith [hx.1])]
  ring

theorem checkpoint14 : shells (fun x => x) (fun x => 3/x) 1 3 = 12*π := by
  rw [cancelShell (fun x => x) 3 1 3 (by norm_num) (by intro x hx; linarith [hx.1])]
  ring

theorem exercise122 : shells (fun x => x) (fun x => 1/x) 1 100 = 198*π := by
  rw [cancelShell (fun x => x) 1 1 100 (by norm_num) (by intro x hx; linarith [hx.1])]
  ring

theorem exercise144 : shells (fun x => 4-x) (fun x => 1/(4-x)) 1 2 = 2*π := by
  rw [cancelShell (fun x => 4-x) 1 1 2 (by norm_num) (by intro x hx; linarith [hx.2])]
  ring

theorem example16 :
    shells (fun x => x) (fun x => Real.sqrt x-1/x) 1 4 = 94*π/5 := by
  rw [shellReduction _ _ (fun x => x*Real.sqrt x-1) 1 4 (by norm_num)
    (by intro x hx; have hp : 0 < x := (by linarith [hx.1]); field_simp <;> ring)]
  have he := squareIntegral (fun x => x*Real.sqrt x-1) 1 2 (by norm_num) (by norm_num)
  rw [one_pow,show (2:ℝ)^2 = 4 by norm_num] at he
  have hu : (∫ x in (1:ℝ)..2, (x^2*Real.sqrt (x^2)-1)*(2*x)) = 47/5 := by
    rw [← example16Integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [Real.sqrt_sq (by linarith [hx.1])]
  rw [he,hu]
  ring

theorem exercise135 :
    shells (fun x => x) (fun x => (1+x^2)/x) 0 2 = 28*π/3 := by
  rw [shellReduction _ _ (fun x => 1+x^2) 0 2 (by norm_num)
    (fun x hx => mul_div_cancel₀ _ hx.1.ne')]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    integral_pow,intervalIntegral.integral_const,smul_eq_mul]
  norm_num <;> ring

/-- Both pieces separated by x = 1 are counted. -/
theorem exercise147 :
    shells (fun y => y) (fun y => y^3-1/y) 1 2 = 52*π/5 := by
  rw [shellReduction _ _ (fun y => y^4-1) 1 2 (by norm_num)
    (by intro y hy; have hp : 0 < y := (by linarith [hy.1]); field_simp <;> ring),exercise147Integral]
  ring

theorem exercise163 (f : ℝ → ℝ) (a : ℝ) :
    shells (fun x => x) (fun x => (1+f x)-f x) 0 a = π*a^2 := by
  simp only [add_sub_cancel_right]
  exact exercise163Base a

/-! ### Radical integrals and standard solids -/

/-- Integrate a multiple of the derivative of g against √g. The radicand
may vanish at either endpoint. -/
theorem rootPrimitive (g f : ℝ → ℝ) (a b k : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
    (hg : Continuous g) (hf : Continuous f)
    (hp : ∀ x ∈ Ioo a b, 0 < g x) (hd : ∀ x, HasDerivAt g (k*f x) x) :
    (∫ x in a..b, f x*Real.sqrt (g x)) =
      2*((Real.sqrt (g b))^3-(Real.sqrt (g a))^3)/(3*k) := by
  have he := evaluate (fun t => 2*(Real.sqrt (g t))^3/(3*k))
    (fun t => f t*Real.sqrt (g t)) a b hab (by fun_prop) (by fun_prop)
  have hc : ∀ x ∈ Ioo a b, HasDerivAt (fun t => 2*(Real.sqrt (g t))^3/(3*k))
      (f x*Real.sqrt (g x)) x := by
    intro x hx
    have hs := Real.sqrt_pos.mpr (hp x hx)
    apply (ddiv (dmul (hasDerivAt_const x (2:ℝ))
      (dpow ((hd x).sqrt (hp x hx).ne') 3)) (hasDerivAt_const x (3*k)) (by positivity)).congr_deriv
    norm_num <;> field_simp <;> ring
  rw [he hc]
  ring

theorem linearRoot (c k a b : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
    (hp : ∀ x ∈ Ioo a b, 0 < c+k*x) :
    (∫ x in a..b, Real.sqrt (c+k*x)) =
      2*((Real.sqrt (c+k*b))^3-(Real.sqrt (c+k*a))^3)/(3*k) := by
  have hd (x : ℝ) : HasDerivAt (fun t => c+k*t) (k*1) x := by
    apply (dadd (hasDerivAt_const x c) (dmul (hasDerivAt_const x k)
      (hasDerivAt_id' x))).congr_deriv
    ring
  simpa only [one_mul] using rootPrimitive (fun t => c+k*t) (fun _ => 1) a b k hab hk
    (by fun_prop) continuous_const hp hd

theorem quadraticRoot (c k a b : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
    (hp : ∀ x ∈ Ioo a b, 0 < c+k*x^2) :
    (∫ x in a..b, x*Real.sqrt (c+k*x^2)) =
      2*((Real.sqrt (c+k*b^2))^3-(Real.sqrt (c+k*a^2))^3)/(3*(2*k)) := by
  apply rootPrimitive (fun x => c+k*x^2) (fun x => x) a b (2*k) hab (by positivity)
    (by fun_prop) continuous_id hp
  intro x
  apply (dadd (hasDerivAt_const x c) (dmul (hasDerivAt_const x k)
    (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem quarticRoot (k b : ℝ) (hb : 0 ≤ b) (hk : 0 < k) :
    (∫ x in (0:ℝ)..b, x^3*Real.sqrt (1+k*x^4)) =
      2*((Real.sqrt (1+k*b^4))^3-1)/(3*(4*k)) := by
  have hd (x : ℝ) : HasDerivAt (fun t => 1+k*t^4) (4*k*x^3) x := by
    apply (dadd (hasDerivAt_const x (1:ℝ)) (dmul (hasDerivAt_const x k)
      (dpow (hasDerivAt_id' x) 4))).congr_deriv
    norm_num <;> ring
  have he := rootPrimitive (fun t => 1+k*t^4) (fun t => t^3) 0 b (4*k) hb
    (by positivity) (by fun_prop) (by fun_prop) (by intro x _; positivity) hd
  simpa using he

theorem exercise123 :
    shells (fun x => x) (fun x => Real.sqrt (1-x^2)) 0 1 = 2*π/3 := by
  have he := quadraticRoot 1 (-1) 0 1 (by norm_num) (by norm_num)
    (by rintro x ⟨hl,hr⟩; nlinarith)
  simp only [neg_one_mul,← sub_eq_add_neg] at he
  rw [shells,he]
  norm_num <;> ring

theorem exercise130 :
    shells (fun y => y) (fun y => Real.sqrt (1-y^2)) 0 1 = 2*π/3 := exercise123

theorem exercise158 (r : ℝ) (hr : 0 < r) :
    shells (fun x => x) (fun x => 2*Real.sqrt (r^2-x^2)) 0 r = 4*π*r^3/3 := by
  have he := quadraticRoot (r^2) (-1) 0 r hr.le (by norm_num)
    (by rintro x ⟨hl,hu⟩; nlinarith)
  simp only [neg_one_mul,← sub_eq_add_neg] at he
  rw [shellReduction _ _ (fun x => 2*(x*Real.sqrt (r^2-x^2))) 0 r hr.le (by intro x _; ring),
    intervalIntegral.integral_const_mul,he]
  simp [Real.sqrt_sq hr.le]
  <;> ring

theorem exercise159 (r h : ℝ) (hr : 0 < r) :
    shells (fun x => x) (fun x => h-h*x/r) 0 r = π*r^2*h/3 := by
  have hd (x : ℝ) : HasDerivAt (fun u => h*u^2/2-h*u^3/(3*r)) (x*(h-h*x/r)) x := by
    apply (dsub (ddiv (dmul (hasDerivAt_const x (h : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by positivity)) (ddiv (dmul (hasDerivAt_const x (h : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (r : ℝ))) (by positivity))).congr_deriv
    norm_num <;> field_simp <;> ring
  rw [shellPrimitive (fun x => x) (fun x => h-h*x/r) (fun u => h*u^2/2-h*u^3/(3*r)) 0 r (by fun_prop) hd]
  field_simp <;> ring

theorem exercise160 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    shells (fun y => y) (fun y => 2*a*Real.sqrt (1-y^2/b^2)) 0 b = 4*π*a*b^2/3 := by
  have he := quadraticRoot 1 (-(1/b^2)) 0 b hb.le (by exact neg_ne_zero.mpr (by positivity))
    (by
      rintro x ⟨hl,hr⟩
      have hh : x^2 < b^2 := by nlinarith
      field_simp
      linarith)
  rw [shellReduction _ _ (fun y => (2*a)*(y*Real.sqrt (1+(-(1/b^2))*y^2)))
    0 b hb.le (by intro x _; rw [show 1+(-(1/b^2))*x^2 = 1-x^2/b^2 by ring]; ring),
    intervalIntegral.integral_const_mul,he,
    show 1+(-(1/b^2))*b^2 = 0 by field_simp <;> ring]
  simp
  <;> field_simp <;> ring


theorem logarithmicShells (a b : ℝ) :
    shells (fun x => x) (fun x => 1/(1+x^2)) a b =
      π*(Real.log (1+b^2)-Real.log (1+a^2)) := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.log (1+t^2)/2) (x*(1/(1+x^2))) x := by
    apply (ddiv ((dadd (hasDerivAt_const x (1:ℝ)) (dpow (hasDerivAt_id' x) 2)).log
      (by positivity)) (hasDerivAt_const x (2:ℝ)) (by norm_num)).congr_deriv
    norm_num <;> field_simp <;> ring
  rw [shellPrimitive (fun x => x) (fun x => 1/(1+x^2)) (fun t => Real.log (1+t^2)/2) a b (by fun_prop (disch := intro x; positivity)) hd]
  ring

theorem exercise124 :
    shells (fun x => x) (fun x => 1/(1+x^2)) 0 1 = π*Real.log 2 := by
  rw [logarithmicShells]
  norm_num

theorem exercise134 :
    shells (fun x => x) (fun x => 1/(1+x^2)) 1 4 = π*(Real.log 17-Real.log 2) := by
  rw [logarithmicShells]
  norm_num

theorem exercise125 :
    shells (fun x => x) (fun x => Real.sin (x^2)) 0 (Real.sqrt π) = 2*π := by
  have hd (x : ℝ) : HasDerivAt (fun t => -Real.cos (t^2)/2) (x*Real.sin (x^2)) x := by
    apply (ddiv ((dpow (hasDerivAt_id' x) 2).cos.neg)
      (hasDerivAt_const x (2:ℝ)) (by norm_num)).congr_deriv
    norm_num <;> ring
  rw [shellPrimitive (fun x => x) (fun x => Real.sin (x^2)) (fun t => -Real.cos (t^2)/2) 0 (Real.sqrt π) (by fun_prop) hd,Real.sq_sqrt Real.pi_pos.le]
  norm_num <;> ring

theorem exercise126 :
    shells (fun x => x) (fun x => 1/Real.sqrt (1-x^2)) 0 (1/2) =
      2*π*(1-Real.sqrt (3/4)) := by
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 0 < 1-x^2 := by
    rcases hx with ⟨hl,hu⟩
    nlinarith
  rw [shells,evaluate (fun t => -Real.sqrt (1-t^2)) (fun x => x*(1/Real.sqrt (1-x^2)))
    0 (1/2) (by norm_num) (by fun_prop)
    (by fun_prop (disch := exact fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne'))]
  · norm_num <;> ring
  intro x hx
  have hh := hp x ⟨hx.1.le,hx.2.le⟩
  apply ((dsub (hasDerivAt_const x (1:ℝ)) (dpow (hasDerivAt_id' x) 2)).sqrt hh.ne').neg.congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise132LowerPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2) ((x)*(1)) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise132Lower :
    shells (fun x => x) (fun x => 1) (0) (1) = π := by
  rw [shellPrimitive (fun x => x) (fun x => 1) (fun u => u^2/2) (0) (1) (by fun_prop) (exercise132LowerPrimitive )]
  ring

theorem exercise132Derivative (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => 3*u^2/4-u^2*(Real.log u)/2) (x*(1-(Real.log x))) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (ddiv (dmul (dpow (hasDerivAt_id' x) 2) (Real.hasDerivAt_log hx)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise132 :
    shells (fun y => y) (fun _ => 1) 0 1 +
    shells (fun y => y) (fun y => 1-Real.log y) 1 (Real.exp 1) =
      π*((Real.exp 1)^2-1)/2 := by
  have hn : ∀ x ∈ Icc 1 (Real.exp 1), x ≠ 0 := fun x hx => ne_of_gt (by linarith [hx.1])
  rw [exercise132Lower,shells,evaluate (fun x => 3*x^2/4-x^2*Real.log x/2)
    (fun x => x*(1-Real.log x)) 1 (Real.exp 1) (by exact Real.one_le_exp_iff.mpr (by norm_num))
    (by fun_prop (disch := exact hn)) (by fun_prop (disch := exact hn))
    (fun x hx => exercise132Derivative x (hn x ⟨hx.1.le,hx.2.le⟩))]
  rw [Real.log_exp,Real.log_one]
  ring

theorem exercise133CorePrimitive (a x : ℝ) :
    HasDerivAt (fun u : ℝ => a*u^2/2-(u-1)*(Real.exp u)) (x*(a-(Real.exp x))) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (a : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dmul (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) (Real.hasDerivAt_exp x))).congr_deriv
  norm_num <;> ring

theorem exercise133Core (a : ℝ) :
    (∫ t in (0)..(1), t*(a-(Real.exp t))) = a/2-1 := by
  rw [primitive (fun u => a*u^2/2-(u-1)*(Real.exp u)) (fun t => t*(a-(Real.exp t))) (by fun_prop) (exercise133CorePrimitive a) (0) (1)]
  norm_num <;> ring

theorem exercise133 :
    shells (fun y => y) (fun y => Real.exp 1-Real.exp y) 0 1 = π*(Real.exp 1-2) := by
  rw [shells,exercise133Core]
  ring

theorem cosMomentPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(Real.sin u)+(Real.cos u)) (x*(Real.cos x)) (x) := by
  apply (dadd (dmul (hasDerivAt_id' x) (Real.hasDerivAt_sin x)) (Real.hasDerivAt_cos x)).congr_deriv
  norm_num <;> ring

theorem cosMoment (a b : ℝ) :
    (∫ t in a..b, t*(Real.cos t)) = (b*(Real.sin b)+(Real.cos b)) - (a*(Real.sin a)+(Real.cos a)) :=
  primitive (fun u => u*(Real.sin u)+(Real.cos u)) (fun t => t*(Real.cos t)) (by fun_prop) (cosMomentPrimitive ) a b

theorem exercise136 :
    shells (fun y => y) Real.cos 0 (π/2) +
    shells (fun y => y) (fun y => -Real.cos y) (π/2) π = 2*π^2 := by
  unfold shells
  simp only [mul_neg, intervalIntegral.integral_neg, cosMoment, Real.sin_zero, Real.cos_zero,
    Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem lowerLobePrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4+u^5/5) ((x)*(4*x^2+x^3)) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 4) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem lowerLobe :
    shells (fun x => x) (fun x => 4*x^2+x^3) (0) (1) = 12*π/5 := by
  rw [shellPrimitive (fun x => x) (fun x => 4*x^2+x^3) (fun u => u^4+u^5/5) (0) (1) (by fun_prop) (lowerLobePrimitive )]
  ring

theorem upperLobePrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4-u^5/5) ((x)*(4*x^2-x^3)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 4) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem upperLobe :
    shells (fun x => x) (fun x => 4*x^2-x^3) (1) (2) = 88*π/5 := by
  rw [shellPrimitive (fun x => x) (fun x => 4*x^2-x^3) (fun u => u^4-u^5/5) (1) (2) (by fun_prop) (upperLobePrimitive )]
  ring

/-- The printed bounds for 137–139 are interpreted as bounds on y.
At a shared radius the negative branch covers the positive branch. -/
theorem exercise137 :
    shells (fun r => r) (fun r => 4*r^2+r^3) 0 1 +
    shells (fun r => r) (fun r => 4*r^2-r^3) 1 2 = 20*π := by
  rw [lowerLobe,upperLobe]
  ring

theorem expMomentPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u^2-2*u+2)*(Real.exp u)) (x*(x*(Real.exp x))) (x) := by
  apply (dmul (dadd (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (2 : ℝ))) (Real.hasDerivAt_exp x)).congr_deriv
  norm_num <;> ring

theorem expMoment (a b : ℝ) :
    (∫ t in a..b, t*(t*(Real.exp t))) = ((b^2-2*b+2)*(Real.exp b)) - ((a^2-2*a+2)*(Real.exp a)) :=
  primitive (fun u => (u^2-2*u+2)*(Real.exp u)) (fun t => t*(t*(Real.exp t))) (by fun_prop) (expMomentPrimitive ) a b

theorem exercise138 :
    shells (fun y => y) (fun y => y*Real.exp y) (-1) 2 =
      2*π*(2*Real.exp 2-5*Real.exp (-1)) := by
  rw [shells,expMoment]
  ring

theorem oscMomentPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)*(u*((Real.sin u)+(Real.cos u))-(Real.sin u))/2) (x*((Real.cos x)*(Real.exp x))) (x) := by
  apply (ddiv (dmul (Real.hasDerivAt_exp x) (dsub (dmul (hasDerivAt_id' x) (dadd (Real.hasDerivAt_sin x) (Real.hasDerivAt_cos x))) (Real.hasDerivAt_sin x))) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem oscMoment (a b : ℝ) :
    (∫ t in a..b, t*((Real.cos t)*(Real.exp t))) = ((Real.exp b)*(b*((Real.sin b)+(Real.cos b))-(Real.sin b))/2) - ((Real.exp a)*(a*((Real.sin a)+(Real.cos a))-(Real.sin a))/2) :=
  primitive (fun u => (Real.exp u)*(u*((Real.sin u)+(Real.cos u))-(Real.sin u))/2) (fun t => t*((Real.cos t)*(Real.exp t))) (by fun_prop) (oscMomentPrimitive ) a b

theorem exercise139 :
    shells (fun y => y) (fun y => Real.cos y*Real.exp y) 0 (π/2) +
    shells (fun y => y) (fun y => -(Real.cos y*Real.exp y)) (π/2) π =
      π^2*Real.exp π + π*(π-2)*Real.exp (π/2) := by
  unfold shells
  simp only [mul_neg,intervalIntegral.integral_neg,oscMoment,Real.sin_zero,Real.cos_zero,
    Real.sin_pi,Real.cos_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring


theorem exercise149Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u/2-(Real.sin (π*u))*(Real.cos (π*u))/(2*π)-u^3/3) ((Real.sin (π*x))^2-x^2) (x) := by
  apply (dsub (dsub (ddiv (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)) (by positivity)) (ddiv (dmul ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_const x (π : ℝ))) (by positivity))) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring_nf
  all_goals rw [Real.cos_sq'] <;> ring

theorem exercise149 (c : ℝ) (hc : Real.sin (π*c) = c) :
    washers (fun y => Real.sin (π*y)) (fun y => y) 0 c =
      π*(c/2-c*Real.cos (π*c)/(2*π)-c^3/3) := by
  rw [washerPrimitive (fun x => Real.sin (π*x)) (fun x => x) (fun u => u/2-(Real.sin (π*u))*(Real.cos (π*u))/(2*π)-u^3/3) 0 c (by fun_prop) exercise149Derivative,hc]
  simp

theorem exercise151Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => ((Real.sin (π*u))-(Real.cos (π*u)))/π^2-u*((Real.sin (π*u))+(Real.cos (π*u)))/π) (x*((Real.sin (π*x))-(Real.cos (π*x)))) (x) := by
  apply (dsub (ddiv (dsub ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos)) (dpow (hasDerivAt_const x (π : ℝ)) 2) (by positivity)) (ddiv (dmul (hasDerivAt_id' x) (dadd ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos))) (hasDerivAt_const x (π : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise151 :
    shells (fun x => x) (fun x => Real.sin (π*x)-Real.cos (π*x)) (1/4) (5/4) =
    2*π*(((Real.sin (π*(5/4))-Real.cos (π*(5/4)))/π^2-
      (5/4)*(Real.sin (π*(5/4))+Real.cos (π*(5/4)))/π)-
      ((Real.sin (π*(1/4))-Real.cos (π*(1/4)))/π^2-
      (1/4)*(Real.sin (π*(1/4))+Real.cos (π*(1/4)))/π)) := by
  exact shellPrimitive (fun x => x) (fun x => Real.sin (π*x)-Real.cos (π*x)) (fun u => (Real.sin (π*u)-Real.cos (π*u))/π^2-u*(Real.sin (π*u)+Real.cos (π*u))/π) _ _ (by fun_prop) exercise151Derivative

theorem exercise156Derivative (a x : ℝ) :
    HasDerivAt (fun u : ℝ => a*u^3/3+(Real.cos (π*u^2))/(2*π)) (x*(a*x-Real.sin (π*x^2))) (x) := by
  apply (dadd (ddiv (dmul (hasDerivAt_const x (a : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by positivity)) (ddiv ((dmul (hasDerivAt_const x (π:ℝ)) (dpow (hasDerivAt_id' x) 2)).cos) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_const x (π : ℝ))) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

def crossoverPrimitive (x : ℝ) := Real.sqrt 2*x^3/3 + Real.cos (π*x^2)/(2*π)

theorem exercise156 :
    shells (fun y => y) (fun y => Real.sqrt 2*y-Real.sin (π*y^2)) 0 (1/2) +
    shells (fun y => y) (fun y => Real.sin (π*y^2)-Real.sqrt 2*y) (1/2) (1/Real.sqrt 2) =
    2*π*(2*crossoverPrimitive (1/2)-crossoverPrimitive 0-crossoverPrimitive (1/Real.sqrt 2)) := by
  have he (a b : ℝ) : shells (fun y => y) (fun y => Real.sqrt 2*y-Real.sin (π*y^2)) a b =
      2*π*(crossoverPrimitive b-crossoverPrimitive a) :=
    shellPrimitive (fun y => y) (fun y => Real.sqrt 2*y-Real.sin (π*y^2)) crossoverPrimitive a b (by fun_prop) (exercise156Derivative (Real.sqrt 2))
  rw [he,show (fun y : ℝ => Real.sin (π*y^2)-Real.sqrt 2*y) =
    (fun y => -(Real.sqrt 2*y-Real.sin (π*y^2))) by funext; ring]
  unfold shells at *
  simp only [mul_neg, intervalIntegral.integral_neg]
  linarith [he (1/2) (1/Real.sqrt 2)]
theorem scaledCircle (r a b : ℝ) (hr : 0 < r) :
    (∫ x in a..b, Real.sqrt (r^2-x^2)) = r^2*(∫ x in a/r..b/r, Real.sqrt (1-x^2)) := by
  have e (x : ℝ) : Real.sqrt (r^2-x^2) = r*Real.sqrt (1-(x/r)^2) := by
    rw [show r^2-x^2 = r^2*(1-(x/r)^2) by field_simp <;> ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y : ℝ => Real.sqrt (1-y^2)) hr.ne',smul_eq_mul]
  ring

theorem circleArea : (∫ x in (-2:ℝ)..2, Real.sqrt (4-x^2)) = 2*π := by
  have h := scaledCircle 2 (-2) 2 (by norm_num)
  norm_num [integral_sqrt_one_sub_sq] at h
  linarith

theorem oddIntegral (f : ℝ → ℝ) (a : ℝ) (h : ∀ t, f (-t) = -f t) :
    (∫ t in -a..a, f t) = 0 := by
  have e := intervalIntegral.integral_comp_neg (a:=-a) (b:=a) f
  simp only [h,intervalIntegral.integral_neg,neg_neg] at e
  linarith


theorem exercise162 :
    shells (fun x => 4-x) (fun x => 2*Real.sqrt (4-x^2)) (-2) 2 = 32*π^2 := by
  have hi := oddIntegral (fun x => x*Real.sqrt (4-x^2)) 2 (by intro x; simp)
  have hc : Continuous (fun x : ℝ => 8*Real.sqrt (4-x^2)) := by fun_prop
  have hd : Continuous (fun x : ℝ => 2*(x*Real.sqrt (4-x^2))) := by fun_prop
  rw [shellReduction _ _ (fun x => 8*Real.sqrt (4-x^2)-2*(x*Real.sqrt (4-x^2))) (-2) 2
    (by norm_num) (by intro x _; ring), intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,circleArea,hi]
  ring

/-! ## 6.4 Length and lateral area -/

def arc (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, Real.sqrt (1+(deriv f x)^2)

def surface (r f : ℝ → ℝ) (a b : ℝ) :=
  2*π*(∫ x in a..b, r x*Real.sqrt (1+(deriv f x)^2))

/-- The mean value theorem gives the exact sample point on a chord. -/
theorem law4 (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, Real.sqrt ((b-a)^2+(f b-f a)^2) =
      (b-a)*Real.sqrt (1+(deriv f c)^2) := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f hab hc hd
  refine ⟨c,hc',?_⟩
  have hu := sub_pos.mpr hab
  rw [he,show (b-a)^2+(f b-f a)^2 = (b-a)^2*(1+((f b-f a)/(b-a))^2) by
    field_simp <;> ring, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu.le]

theorem law5 (f d : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) :
    arc f a b = ∫ x in a..b, Real.sqrt (1+(d x)^2) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  rw [(hd x hx).deriv]

theorem law6 (r f d : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) :
    surface r f a b = 2*π*(∫ x in a..b, r x*Real.sqrt (1+(d x)^2)) := by
  unfold surface
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  rw [(hd x hx).deriv]


theorem example19Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example19 :
    arc (fun x => x^2) (1) (3) =
      (∫ x in (1)..(3), Real.sqrt (1+(2*x)^2)) := by
  apply law5 _ (fun x => 2*x) (1) (3) (by norm_num)
  intro x hx
  exact example19Derivative x

theorem checkpoint19Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin u)) ((Real.cos x)) (x) := by
  apply (Real.hasDerivAt_sin x).congr_deriv
  norm_num <;> field_simp <;> ring

theorem checkpoint19 :
    arc (fun x => (Real.sin x)) (0) (π) =
      (∫ x in (0)..(π), Real.sqrt (1+((Real.cos x))^2)) := by
  apply law5 _ (fun x => (Real.cos x)) (0) (π) (by linarith [Real.pi_pos])
  intro x hx
  exact checkpoint19Derivative x

theorem example20Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^3) (9*x^2) (x) := by
  apply (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example20 :
    arc (fun x => 3*x^3) (1) (2) =
      (∫ x in (1)..(2), Real.sqrt (1+(9*x^2)^2)) := by
  apply law5 _ (fun x => 9*x^2) (1) (2) (by norm_num)
  intro x hx
  exact example20Derivative x

theorem checkpoint20Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem checkpoint20 :
    arc (fun x => 1/x) (1) (4) =
      (∫ x in (1)..(4), Real.sqrt (1+(-1/x^2)^2)) := by
  apply law5 _ (fun x => -1/x^2) (1) (4) (by norm_num)
  intro x hx
  exact checkpoint20Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem example22IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3) (x^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example22Integral :
    surface (fun x => x^3/3) (fun x => x^3/3) (0) (2) =
      2*π*(∫ x in (0)..(2), (x^3/3)*Real.sqrt (1+(x^2)^2)) := by
  apply law6 _ _ (fun x => x^2) (0) (2) (by norm_num)
  intro x hx
  exact example22IntegralDerivative x

theorem exercise165IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u) (5) (x) := by
  apply (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise165Integral :
    arc (fun x => 5*x) (0) (2) =
      (∫ x in (0)..(2), Real.sqrt (1+(5)^2)) := by
  apply law5 _ (fun x => 5) (0) (2) (by norm_num)
  intro x hx
  exact exercise165IntegralDerivative x

theorem exercise166IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 25-u/2) (-1/2) (x) := by
  apply (dsub (hasDerivAt_const x (25 : ℝ)) (ddiv (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise166Integral :
    arc (fun x => 25-x/2) (1) (4) =
      (∫ x in (1)..(4), Real.sqrt (1+(-1/2)^2)) := by
  apply law5 _ (fun x => -1/2) (1) (4) (by norm_num)
  intro x hx
  exact exercise166IntegralDerivative x

theorem exercise167IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u) (4) (x) := by
  apply (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise167Integral :
    arc (fun x => 4*x) (-1) (1) =
      (∫ x in (-1)..(1), Real.sqrt (1+(4)^2)) := by
  apply law5 _ (fun x => 4) (-1) (1) (by norm_num)
  intro x hx
  exact exercise167IntegralDerivative x

theorem exercise170IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise170Integral :
    surface (fun x => x) (fun x => x^2) (1) (3) =
      2*π*(∫ x in (1)..(3), (x)*Real.sqrt (1+(2*x)^2)) := by
  apply law6 _ _ (fun x => 2*x) (1) (3) (by norm_num)
  intro x hx
  exact exercise170IntegralDerivative x

theorem exercise175Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)) ((Real.exp x)) (x) := by
  apply (Real.hasDerivAt_exp x).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise175 :
    arc (fun x => (Real.exp x)) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+((Real.exp x))^2)) := by
  apply law5 _ (fun x => (Real.exp x)) (0) (1) (by norm_num)
  intro x hx
  exact exercise175Derivative x

theorem exercise176IntegralDerivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u^3/3+1/(4*u)) (x^2-1/(4*x^2)) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by positivity)) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise176Integral :
    arc (fun x => x^3/3+1/(4*x)) (1) (3) =
      (∫ x in (1)..(3), Real.sqrt (1+(x^2-1/(4*x^2))^2)) := by
  apply law5 _ (fun x => x^2-1/(4*x^2)) (1) (3) (by norm_num)
  intro x hx
  exact exercise176IntegralDerivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise177IntegralDerivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u^4/4+1/(8*u^2)) (x^3-1/(4*x^3)) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by positivity)) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (8 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise177Integral :
    arc (fun x => x^4/4+1/(8*x^2)) (1) (2) =
      (∫ x in (1)..(2), Real.sqrt (1+(x^3-1/(4*x^3))^2)) := by
  apply law5 _ (fun x => x^3-1/(4*x^3)) (1) (2) (by norm_num)
  intro x hx
  exact exercise177IntegralDerivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise178IntegralDerivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 2*(Real.sqrt u)^3/3-(Real.sqrt u)/2) ((Real.sqrt x)-1/(4*(Real.sqrt x))) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx.ne') 3)) (hasDerivAt_const x (3 : ℝ)) (by positivity)) (ddiv (Real.hasDerivAt_sqrt hx.ne') (hasDerivAt_const x (2 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise178Integral :
    arc (fun x => 2*(Real.sqrt x)^3/3-(Real.sqrt x)/2) (1) (4) =
      (∫ x in (1)..(4), Real.sqrt (1+((Real.sqrt x)-1/(4*(Real.sqrt x)))^2)) := by
  apply law5 _ (fun x => (Real.sqrt x)-1/(4*(Real.sqrt x))) (1) (4) (by norm_num)
  intro x hx
  exact exercise178IntegralDerivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise180Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin u)) ((Real.cos x)) (x) := by
  apply (Real.hasDerivAt_sin x).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise180 :
    arc (fun x => (Real.sin x)) (0) (π) =
      (∫ x in (0)..(π), Real.sqrt (1+((Real.cos x))^2)) := by
  apply law5 _ (fun x => (Real.cos x)) (0) (π) (by linarith [Real.pi_pos])
  intro x hx
  exact exercise180Derivative x

theorem exercise181IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (5-4*u)/3) (-4/3) (x) := by
  apply (ddiv (dsub (hasDerivAt_const x (5 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (3 : ℝ)) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise181Integral :
    arc (fun x => (5-4*x)/3) (0) (4) =
      (∫ x in (0)..(4), Real.sqrt (1+(-4/3)^2)) := by
  apply law5 _ (fun x => -4/3) (0) (4) (by norm_num)
  intro x hx
  exact exercise181IntegralDerivative x

theorem exercise182IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => ((Real.exp u)+(Real.exp (-u)))/2) (((Real.exp x)-(Real.exp (-x)))/2) (x) := by
  apply (ddiv (dadd (Real.hasDerivAt_exp x) ((hasDerivAt_id' x).neg.exp)) (hasDerivAt_const x (2 : ℝ)) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise182Integral :
    arc (fun x => ((Real.exp x)+(Real.exp (-x)))/2) (-1) (1) =
      (∫ x in (-1)..(1), Real.sqrt (1+(((Real.exp x)-(Real.exp (-x)))/2)^2)) := by
  apply law5 _ (fun x => ((Real.exp x)-(Real.exp (-x)))/2) (-1) (1) (by norm_num)
  intro x hx
  exact exercise182IntegralDerivative x

theorem exercise184Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise184 :
    arc (fun x => x^2) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+(2*x)^2)) := by
  apply law5 _ (fun x => 2*x) (0) (1) (by norm_num)
  intro x hx
  exact exercise184Derivative x

theorem exercise185Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (Real.sqrt u)) (1/(2*(Real.sqrt x))) (x) := by
  apply (Real.hasDerivAt_sqrt hx.ne').congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise185 :
    arc (fun x => (Real.sqrt x)) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+(1/(2*(Real.sqrt x)))^2)) := by
  apply law5 _ (fun x => 1/(2*(Real.sqrt x))) (0) (1) (by norm_num)
  intro x hx
  exact exercise185Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise187Derivative (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.tan u)) (1/(Real.cos x)^2) (x) := by
  apply (Real.hasDerivAt_tan hx).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise187 :
    arc (fun x => (Real.tan x)) (0) (3/4) =
      (∫ x in (0)..(3/4), Real.sqrt (1+(1/(Real.cos x)^2)^2)) := by
  apply law5 _ (fun x => 1/(Real.cos x)^2) (0) (3/4) (by norm_num)
  intro x hx
  exact exercise187Derivative x (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_gt_three],by linarith [hx.2,Real.pi_gt_three]⟩).ne'

theorem exercise188Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos u)^2) (-2*(Real.cos x)*(Real.sin x)) (x) := by
  apply (dpow (Real.hasDerivAt_cos x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise188 :
    arc (fun x => (Real.cos x)^2) (-π/2) (π/2) =
      (∫ x in (-π/2)..(π/2), Real.sqrt (1+(-2*(Real.cos x)*(Real.sin x))^2)) := by
  apply law5 _ (fun x => -2*(Real.cos x)*(Real.sin x)) (-π/2) (π/2) (by linarith [Real.pi_pos])
  intro x hx
  exact exercise188Derivative x

theorem exercise189Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp ((Real.log 4)*u))) ((Real.log 4)*(Real.exp ((Real.log 4)*x))) (x) := by
  apply ((dmul (hasDerivAt_const x ((Real.log 4):ℝ)) (hasDerivAt_id' x)).exp).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise189 :
    arc (fun x => (Real.exp ((Real.log 4)*x))) (0) (2) =
      (∫ x in (0)..(2), Real.sqrt (1+((Real.log 4)*(Real.exp ((Real.log 4)*x)))^2)) := by
  apply law5 _ (fun x => (Real.log 4)*(Real.exp ((Real.log 4)*x))) (0) (2) (by norm_num)
  intro x hx
  exact exercise189Derivative x

theorem exercise190Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (Real.log u)) (1/x) (x) := by
  apply (Real.hasDerivAt_log hx.ne').congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise190 :
    arc (fun x => (Real.log x)) (1/Real.exp 1) (Real.exp 1) =
      (∫ x in (1/Real.exp 1)..(Real.exp 1), Real.sqrt (1+(1/x)^2)) := by
  apply law5 _ (fun x => 1/x) (1/Real.exp 1) (Real.exp 1) (by have he := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1); exact le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) he |>.trans (by norm_num : (1:ℝ)/1 ≤ 1)) he)
  intro x hx
  exact exercise190Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise192IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3) (3*x^2) (x) := by
  apply (dpow (hasDerivAt_id' x) 3).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise192Integral :
    surface (fun x => x^3) (fun x => x^3) (0) (1) =
      2*π*(∫ x in (0)..(1), (x^3)*Real.sqrt (1+(3*x^2)^2)) := by
  apply law6 _ _ (fun x => 3*x^2) (0) (1) (by norm_num)
  intro x hx
  exact exercise192IntegralDerivative x

theorem exercise193IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 7*u) (7) (x) := by
  apply (dmul (hasDerivAt_const x (7 : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise193Integral :
    surface (fun x => |7*x|) (fun x => 7*x) (-1) (1) =
      2*π*(∫ x in (-1)..(1), (|7*x|)*Real.sqrt (1+(7)^2)) := by
  apply law6 _ _ (fun x => 7) (-1) (1) (by norm_num)
  intro x hx
  exact exercise193IntegralDerivative x

theorem exercise194Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u^2) (-2/x^3) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise194 :
    surface (fun x => 1/x^2) (fun x => 1/x^2) (1) (3) =
      2*π*(∫ x in (1)..(3), (1/x^2)*Real.sqrt (1+(-2/x^3)^2)) := by
  apply law6 _ _ (fun x => -2/x^3) (1) (3) (by norm_num)
  intro x hx
  exact exercise194Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise197IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u) (5) (x) := by
  apply (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise197Integral :
    surface (fun x => 5*x) (fun x => 5*x) (1) (5) =
      2*π*(∫ x in (1)..(5), (5*x)*Real.sqrt (1+(5)^2)) := by
  apply law6 _ _ (fun x => 5) (1) (5) (by norm_num)
  intro x hx
  exact exercise197IntegralDerivative x

theorem exercise198Derivative (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.tan u)) (1/(Real.cos x)^2) (x) := by
  apply (Real.hasDerivAt_tan hx).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise198 :
    surface (fun x => |(Real.tan x)|) (fun x => (Real.tan x)) (-π/4) (π/4) =
      2*π*(∫ x in (-π/4)..(π/4), (|(Real.tan x)|)*Real.sqrt (1+(1/(Real.cos x)^2)^2)) := by
  apply law6 _ _ (fun x => 1/(Real.cos x)^2) (-π/4) (π/4) (by linarith [Real.pi_pos])
  intro x hx
  exact exercise198Derivative x (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_gt_three],by linarith [hx.2,Real.pi_gt_three]⟩).ne'

theorem exercise199IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise199Integral :
    surface (fun x => x) (fun x => x^2) (0) (2) =
      2*π*(∫ x in (0)..(2), (x)*Real.sqrt (1+(2*x)^2)) := by
  apply law6 _ _ (fun x => 2*x) (0) (2) (by norm_num)
  intro x hx
  exact exercise199IntegralDerivative x

theorem exercise200IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2+1/2) (x) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by positivity)) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_const x (2 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise200Integral :
    surface (fun x => x) (fun x => x^2/2+1/2) (0) (1) =
      2*π*(∫ x in (0)..(1), (x)*Real.sqrt (1+(x)^2)) := by
  apply law6 _ _ (fun x => x) (0) (1) (by norm_num)
  intro x hx
  exact exercise200IntegralDerivative x

theorem exercise201IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u+1) (1) (x) := by
  apply (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise201Integral :
    surface (fun x => x) (fun x => x+1) (0) (3) =
      2*π*(∫ x in (0)..(3), (x)*Real.sqrt (1+(1)^2)) := by
  apply law6 _ _ (fun x => 1) (0) (3) (by norm_num)
  intro x hx
  exact exercise201IntegralDerivative x

theorem exercise202Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise202 :
    surface (fun x => x) (fun x => 1/x) (1/2) (1) =
      2*π*(∫ x in (1/2)..(1), (x)*Real.sqrt (1+(-1/x^2)^2)) := by
  apply law6 _ _ (fun x => -1/x^2) (1/2) (1) (by norm_num)
  intro x hx
  exact exercise202Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise203IntegralDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3) (3*x^2) (x) := by
  apply (dpow (hasDerivAt_id' x) 3).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise203Integral :
    surface (fun x => x^3) (fun x => x^3) (1) (3) =
      2*π*(∫ x in (1)..(3), (x^3)*Real.sqrt (1+(3*x^2)^2)) := by
  apply law6 _ _ (fun x => 3*x^2) (1) (3) (by norm_num)
  intro x hx
  exact exercise203IntegralDerivative x

theorem exercise204Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^4) (12*x^3) (x) := by
  apply (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 4)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise204 :
    surface (fun x => x) (fun x => 3*x^4) (0) (1) =
      2*π*(∫ x in (0)..(1), (x)*Real.sqrt (1+(12*x^3)^2)) := by
  apply law6 _ _ (fun x => 12*x^3) (0) (1) (by norm_num)
  intro x hx
  exact exercise204Derivative x

theorem exercise205Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/(Real.sqrt u)) (-1/(2*(Real.sqrt x)^3)) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (Real.hasDerivAt_sqrt hx.ne') (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise205 :
    surface (fun x => x) (fun x => 1/(Real.sqrt x)) (1) (3) =
      2*π*(∫ x in (1)..(3), (x)*Real.sqrt (1+(-1/(2*(Real.sqrt x)^3))^2)) := by
  apply law6 _ _ (fun x => -1/(2*(Real.sqrt x)^3)) (1) (3) (by norm_num)
  intro x hx
  exact exercise205Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise206Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos u)) (-(Real.sin x)) (x) := by
  apply (Real.hasDerivAt_cos x).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise206 :
    surface (fun x => x) (fun x => (Real.cos x)) (0) (π/2) =
      2*π*(∫ x in (0)..(π/2), (x)*Real.sqrt (1+(-(Real.sin x))^2)) := by
  apply law6 _ _ (fun x => -(Real.sin x)) (0) (π/2) (by linarith [Real.pi_pos])
  intro x hx
  exact exercise206Derivative x

theorem exercise209Derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise209 :
    surface (fun x => 1/x) (fun x => 1/x) (1/2) (1) =
      2*π*(∫ x in (1/2)..(1), (1/x)*Real.sqrt (1+(-1/x^2)^2)) := by
  apply law6 _ _ (fun x => -1/x^2) (1/2) (1) (by norm_num)
  intro x hx
  exact exercise209Derivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise210Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => 24*(Real.exp (-u/2))-24) (-12*(Real.exp (-x/2))) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (24 : ℝ)) ((ddiv (hasDerivAt_id' x).neg (hasDerivAt_const x (2:ℝ)) (by norm_num)).exp)) (hasDerivAt_const x (24 : ℝ))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise210 :
    arc (fun x => 24*(Real.exp (-x/2))-24) (0) (2*Real.log 24) =
      (∫ x in (0)..(2*Real.log 24), Real.sqrt (1+(-12*(Real.exp (-x/2)))^2)) := by
  apply law5 _ (fun x => -12*(Real.exp (-x/2))) (0) (2*Real.log 24) (by have := Real.log_pos (by norm_num : (1:ℝ)<24); positivity)
  intro x hx
  exact exercise210Derivative x

theorem exercise213SquareDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise213Square :
    arc (fun x => x^2) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+(2*x)^2)) := by
  apply law5 _ (fun x => 2*x) (0) (1) (by norm_num)
  intro x hx
  exact exercise213SquareDerivative x

theorem exercise213SixthDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^6) (6*x^5) (x) := by
  apply (dpow (hasDerivAt_id' x) 6).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise213Sixth :
    arc (fun x => x^6) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+(6*x^5)^2)) := by
  apply law5 _ (fun x => 6*x^5) (0) (1) (by norm_num)
  intro x hx
  exact exercise213SixthDerivative x

theorem exercise213Derivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^10) (10*x^9) (x) := by
  apply (dpow (hasDerivAt_id' x) 10).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise213 :
    arc (fun x => x^10) (0) (1) =
      (∫ x in (0)..(1), Real.sqrt (1+(10*x^9)^2)) := by
  apply law5 _ (fun x => 10*x^9) (0) (1) (by norm_num)
  intro x hx
  exact exercise213Derivative x

theorem exercise215HalfDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2) (x) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise215Half :
    arc (fun x => x^2/2) (0) (2) =
      (∫ x in (0)..(2), Real.sqrt (1+(x)^2)) := by
  apply law5 _ (fun x => x) (0) (2) (by norm_num)
  intro x hx
  exact exercise215HalfDerivative x

theorem exercise216HyperbolaDerivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise216Hyperbola :
    arc (fun x => 1/x) (1) (2) =
      (∫ x in (1)..(2), Real.sqrt (1+(-1/x^2)^2)) := by
  apply law5 _ (fun x => -1/x^2) (1) (2) (by norm_num)
  intro x hx
  exact exercise216HyperbolaDerivative x (by linarith [hx.1, Real.exp_pos 1, show 0 < 1 / Real.exp 1 by positivity])

theorem exercise216LineDerivative (x : ℝ) :
    HasDerivAt (fun u : ℝ => (3-u)/2) (-1/2) (x) := by
  apply (ddiv (dsub (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ)) (by positivity)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise216Line :
    arc (fun x => (3-x)/2) (1) (2) =
      (∫ x in (1)..(2), Real.sqrt (1+(-1/2)^2)) := by
  apply law5 _ (fun x => -1/2) (1) (2) (by norm_num)
  intro x hx
  exact exercise216LineDerivative x


theorem exercise168 (m k a b : ℝ) (hab : a ≤ b) :
    arc (fun x => m*x+k) a b = Real.sqrt ((b-a)^2+((m*b+k)-(m*a+k))^2) := by
  have hd (x : ℝ) : HasDerivAt (fun t => m*t+k) m x := by
    apply (dadd (dmul (hasDerivAt_const x m) (hasDerivAt_id' x))
      (hasDerivAt_const x k)).congr_deriv
    ring
  rw [law5 _ (fun _ => m) a b hab (fun x _ => hd x),intervalIntegral.integral_const,
    smul_eq_mul,show (b-a)^2+((m*b+k)-(m*a+k))^2 = (b-a)^2*(1+m^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr hab)]

theorem threeHalves (c a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    arc (fun x => c*(Real.sqrt x)^3) a b =
    2*((Real.sqrt (1+(3*c/2)^2*b))^3-(Real.sqrt (1+(3*c/2)^2*a))^3)/(3*(3*c/2)^2) := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => c*(Real.sqrt t)^3) (3*c/2*Real.sqrt x) x := by
    have hu := lt_of_le_of_lt ha hx.1
    apply (dmul (hasDerivAt_const x c) (dpow (Real.hasDerivAt_sqrt hu.ne') 3)).congr_deriv
    norm_num <;> field_simp <;> ring
  rw [law5 _ (fun x => 3*c/2*Real.sqrt x) a b hab hd,← linearRoot 1 ((3*c/2)^2) a b hab
    (by positivity) (by intro x hx; have := lt_of_le_of_lt ha hx.1; positivity)]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  rw [mul_pow,Real.sq_sqrt (ha.trans hx.1.le)]

theorem example18 :
    arc (fun x => (2)*(Real.sqrt x)^3) 0 1 =
      2*((Real.sqrt (1+(3*(2)/2)^2*1))^3-(Real.sqrt (1+(3*(2)/2)^2*0))^3)/
        (3*(3*(2)/2)^2) :=
  threeHalves (2) 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem checkpoint18 :
    arc (fun x => (4/3)*(Real.sqrt x)^3) 0 1 =
      2*((Real.sqrt (1+(3*(4/3)/2)^2*1))^3-(Real.sqrt (1+(3*(4/3)/2)^2*0))^3)/
        (3*(3*(4/3)/2)^2) :=
  threeHalves (4/3) 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem exercise171 :
    arc (fun x => (1)*(Real.sqrt x)^3) 0 1 =
      2*((Real.sqrt (1+(3*(1)/2)^2*1))^3-(Real.sqrt (1+(3*(1)/2)^2*0))^3)/
        (3*(3*(1)/2)^2) :=
  threeHalves (1) 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem exercise172 :
    arc (fun x => (1)*(Real.sqrt x)^3) 1 4 =
      2*((Real.sqrt (1+(3*(1)/2)^2*4))^3-(Real.sqrt (1+(3*(1)/2)^2*1))^3)/
        (3*(3*(1)/2)^2) :=
  threeHalves (1) 1 4 (by norm_num) (by norm_num) (by norm_num)

theorem exercise183 :
    arc (fun x => (5)*(Real.sqrt x)^3) 0 1 =
      2*((Real.sqrt (1+(3*(5)/2)^2*1))^3-(Real.sqrt (1+(3*(5)/2)^2*0))^3)/
        (3*(3*(5)/2)^2) :=
  threeHalves (5) 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem exercise165 :
    arc (fun x => 5*x) (0) (2) = 2*Real.sqrt 26 := by
  rw [exercise165Integral,intervalIntegral.integral_const,smul_eq_mul]
  norm_num <;> ring

theorem exercise166 :
    arc (fun x => 25-x/2) (1) (4) = 3*Real.sqrt (5/4) := by
  rw [exercise166Integral,intervalIntegral.integral_const,smul_eq_mul]
  norm_num <;> ring

theorem exercise167 :
    arc (fun x => 4*x) (-1) (1) = 2*Real.sqrt 17 := by
  rw [exercise167Integral,intervalIntegral.integral_const,smul_eq_mul]
  norm_num <;> ring

theorem exercise181 :
    arc (fun x => (5-4*x)/3) (0) (4) = 4*Real.sqrt (25/9) := by
  rw [exercise181Integral,intervalIntegral.integral_const,smul_eq_mul]
  norm_num <;> ring

theorem rootSurface (c k a b : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
    (hp : ∀ x ∈ Ioo a b, 0 < c+k*x) :
    surface (fun x => Real.sqrt (c+k*x)) (fun x => Real.sqrt (c+k*x)) a b =
    2*π*(2*((Real.sqrt ((c+k^2/4)+k*b))^3-(Real.sqrt ((c+k^2/4)+k*a))^3)/(3*k)) := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => Real.sqrt (c+k*t)) (k/(2*Real.sqrt (c+k*x))) x := by
    apply ((dadd (hasDerivAt_const x c) (dmul (hasDerivAt_const x k)
      (hasDerivAt_id' x))).sqrt (hp x hx).ne').congr_deriv
    ring
  rw [law6 _ _ (fun x => k/(2*Real.sqrt (c+k*x))) a b hab hd,
    ← linearRoot (c+k^2/4) k a b hab hk (by intro x hx; nlinarith [hp x hx])]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  have hu := hp x hx
  rw [← Real.sqrt_mul hu.le]
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt hu.le]
  field_simp <;> ring

theorem example21 :
    surface Real.sqrt Real.sqrt 1 4 = 2*π*(2*((Real.sqrt (17/4))^3-(Real.sqrt (5/4))^3)/3) := by
  have he := rootSurface 0 1 1 4 (by norm_num) (by norm_num) (by intro x hx; linarith [hx.1])
  norm_num at he ⊢
  exact he

theorem exercise169 :
    surface Real.sqrt Real.sqrt 1 4 = 2*π*(2*((Real.sqrt (17/4))^3-(Real.sqrt (5/4))^3)/3) :=
  example21

theorem exercise191 :
    surface Real.sqrt Real.sqrt 2 6 = 2*π*(2*((Real.sqrt (25/4))^3-(Real.sqrt (9/4))^3)/3) := by
  have he := rootSurface 0 1 2 6 (by norm_num) (by norm_num) (by intro x hx; linarith [hx.1])
  norm_num at he ⊢
  exact he

theorem checkpoint21 :
    surface (fun x => Real.sqrt (1-x)) (fun x => Real.sqrt (1-x)) 0 (1/2) =
      2*π*(2*((Real.sqrt (3/4))^3-(Real.sqrt (5/4))^3)/(-3)) := by
  have he := rootSurface 1 (-1) 0 (1/2) (by norm_num) (by norm_num) (by intro x hx; linarith [hx.2])
  norm_num [← sub_eq_add_neg] at he ⊢
  exact he

theorem zone (r a b : ℝ) (hr : 0 < r) (ha : -r ≤ a) (hb : b ≤ r) (hab : a ≤ b) :
    surface (fun x => Real.sqrt (r^2-x^2)) (fun x => Real.sqrt (r^2-x^2)) a b =
    2*π*((b-a)*r) := by
  have hp (x : ℝ) (hx : x ∈ Ioo a b) : 0 < r^2-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr (lt_of_lt_of_le hx.2 hb))
      (show 0 < r+x by linarith [hx.1])]
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => Real.sqrt (r^2-t^2)) (-x/Real.sqrt (r^2-x^2)) x := by
    apply ((dsub (hasDerivAt_const x (r^2)) (dpow (hasDerivAt_id' x) 2)).sqrt
      (hp x hx).ne').congr_deriv
    norm_num <;> ring
  rw [law6 _ _ (fun x => -x/Real.sqrt (r^2-x^2)) a b hab hd]
  congr 1
  calc
    _ = ∫ _x in a..b, r := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro x hx
      dsimp only
      have hu := hp x hx
      rw [← Real.sqrt_mul hu.le,div_pow,Real.sq_sqrt hu.le,
        show (r^2-x^2)*(1+(-x)^2/(r^2-x^2)) = r^2 by field_simp <;> ring,
        Real.sqrt_sq hr.le]
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]

theorem checkpoint22 :
    surface (fun x => Real.sqrt (9-x^2)) (fun x => Real.sqrt (9-x^2)) 0 2 = 12*π := by
  have h := zone 3 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem exercise195 :
    surface (fun x => Real.sqrt (4-x^2)) (fun x => Real.sqrt (4-x^2)) 0 2 = 8*π := by
  have h := zone 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem exercise196 :
    surface (fun x => Real.sqrt (4-x^2)) (fun x => Real.sqrt (4-x^2)) (-1) 1 = 8*π := by
  have h := zone 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem exercise208 :
    surface (fun x => Real.sqrt ((1/2)^2-x^2)) (fun x => Real.sqrt ((1/2)^2-x^2))
      (-Real.sqrt 3/4) (1/2) + 2*π*(1/4)*(1/3) = π*(2/3+Real.sqrt 3/4) := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [zone (1/2) _ _ (by norm_num) (by nlinarith) (by norm_num) (by linarith [Real.sqrt_nonneg 3])]
  ring

/-- Lamp base, parametrized by (1 + sin t, cos t), with unit speed. -/
theorem exercise207 :
    2*π*(∫ t in (0:ℝ)..π/2, (1+Real.sin t)*Real.sqrt ((Real.cos t)^2+(-Real.sin t)^2)) =
    2*π*(π/2+1) := by
  have he (x : ℝ) : (1+Real.sin x)*Real.sqrt ((Real.cos x)^2+(-Real.sin x)^2) =
      1+Real.sin x := by rw [neg_sq,add_comm ((Real.cos x)^2),Real.sin_sq_add_cos_sq,
        Real.sqrt_one,mul_one]
  simp_rw [he]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _),integral_sin,intervalIntegral.integral_const]
  simp

theorem absoluteIntegral {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, |x|) = (a^2+b^2)/2 := by
  have hc : Continuous (fun x : ℝ => |x|) := continuous_id.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b)]
  have l : (∫ x in a..0, |x|) = ∫ x in a..0, -x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    exact fun x hx => abs_of_nonpos hx.2
  have r : (∫ x in (0:ℝ)..b, |x|) = ∫ x in (0:ℝ)..b, x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb]
    exact fun x hx => abs_of_nonneg hx.1
  rw [l,r,intervalIntegral.integral_neg,integral_id,integral_id]
  ring



theorem example22 :
    surface (fun x => x^3/3) (fun x => x^3/3) 0 2 = π*((Real.sqrt 17)^3-1)/9 := by
  rw [example22Integral]
  have h := quarticRoot 1 2 (by norm_num) (by norm_num)
  norm_num at h
  have he (x : ℝ) : x^3/3*Real.sqrt (1+(x^2)^2) = (x^3*Real.sqrt (1+x^4))/3 := by
    rw [← pow_mul]
    norm_num <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,h]
  ring

theorem cubeSurface (b : ℝ) (hb : 0 ≤ b) :
    (∫ x in (0:ℝ)..b, x^3*Real.sqrt (1+(3*x^2)^2)) =
    2*((Real.sqrt (1+9*b^4))^3-1)/(3*(4*9)) := by
  rw [← quarticRoot 9 b hb (by norm_num)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [show (3*x^2)^2 = 9*x^4 by ring]

theorem exercise192 :
    surface (fun x => x^3) (fun x => x^3) 0 1 = π*((Real.sqrt 10)^3-1)/27 := by
  rw [exercise192Integral,cubeSurface _ (by norm_num)]
  norm_num <;> ring

/-- Use x = y³ to describe the cube-root graph. -/
theorem exercise203 :
    surface (fun x => x^3) (fun x => x^3) 1 3 =
      π*((Real.sqrt 730)^3-(Real.sqrt 10)^3)/27 := by
  have hi := splitIntegral (fun x => x^3*Real.sqrt (1+(3*x^2)^2)) (by fun_prop) 0 1 3
  rw [cubeSurface _ (by norm_num),cubeSurface _ (by norm_num)] at hi
  rw [exercise203Integral]
  norm_num at hi
  rw [show (∫ x in (1:ℝ)..3, x^3*Real.sqrt (1+(3*x^2)^2)) =
    ((Real.sqrt 730)^3-(Real.sqrt 10)^3)/54 by linarith]
  ring

theorem exercise170 :
    surface (fun x => x) (fun x => x^2) 1 3 =
    π*((Real.sqrt 37)^3-(Real.sqrt 5)^3)/6 := by
  rw [exercise170Integral]
  simp_rw [show ∀ x : ℝ, (2*x)^2 = 4*x^2 by intro x; ring]
  rw [quadraticRoot 1 4 1 3 (by norm_num) (by norm_num) (by intro x _; positivity)]
  norm_num <;> ring

theorem exercise199 :
    surface (fun x => x) (fun x => x^2) 0 2 =
    π*((Real.sqrt 17)^3-1)/6 := by
  rw [exercise199Integral]
  simp_rw [show ∀ x : ℝ, (2*x)^2 = 4*x^2 by intro x; ring]
  rw [quadraticRoot 1 4 0 2 (by norm_num) (by norm_num) (by intro x _; positivity)]
  norm_num <;> ring

theorem exercise200 :
    surface (fun x => x) (fun x => x^2/2+1/2) 0 1 =
    2*π*((Real.sqrt 2)^3-1)/3 := by
  have h := quadraticRoot 1 1 0 1 (by norm_num) (by norm_num) (by intro x _; positivity)
  norm_num at h
  rw [exercise200Integral,h]
  ring

theorem exercise201 :
    surface (fun x => x) (fun x => x+1) 0 3 = 9*π*Real.sqrt 2 := by
  rw [exercise201Integral,intervalIntegral.integral_mul_const,integral_id]
  norm_num <;> ring

theorem exercise197 :
    surface (fun x => 5*x) (fun x => 5*x) 1 5 = 120*π*Real.sqrt 26 := by
  rw [exercise197Integral,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    integral_id]
  norm_num <;> ring

theorem exercise193 :
    surface (fun x => |7*x|) (fun x => 7*x) (-1) 1 = 14*π*Real.sqrt 50 := by
  rw [exercise193Integral,intervalIntegral.integral_mul_const]
  simp_rw [abs_mul]
  rw [intervalIntegral.integral_const_mul,absoluteIntegral (by norm_num) (by norm_num)]
  norm_num <;> ring

theorem exercise215 :
    arc (fun y => y^2/2) 0 2 = 2*arc (fun y => y^2) 0 1 := by
  rw [exercise215Half,exercise184]
  have he := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := 2)
    (fun x : ℝ => Real.sqrt (1+(2*x)^2)) (by norm_num : (2:ℝ) ≠ 0)
  rw [smul_eq_mul] at he
  simp only [zero_div,div_self (by norm_num : (2:ℝ) ≠ 0),
    show ∀ x : ℝ, 2*(x/2) = x by intro x; ring] at he
  exact he


/-- The derivative of a three-halves power composed with an inner graph. -/
theorem derivativeThreeHalves {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) (hp : 0 < f x) :
    HasDerivAt (fun t => (Real.sqrt (f t))^3) (3*Real.sqrt (f x)*d/2) x := by
  apply (dpow (hd.sqrt hp.ne') 3).congr_deriv
  norm_num <;> field_simp <;> ring

theorem speed173Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3+u) (x^2+1) (x) := by
  apply (dadd (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem speed173 :
    (∫ t in (0)..(1), t^2+1) = 4/3 := by
  rw [primitive (fun u => u^3/3+u) (fun t => t^2+1) (by fun_prop) (speed173Primitive ) (0) (1)]
  norm_num <;> ring

theorem exercise173 :
    arc (fun x => (Real.sqrt (x^2+2))^3/3) 0 1 = 4/3 := by
  rw [← speed173]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)
  intro x hx
  have hp : 0 < x^2+2 := by nlinarith [hx.1]
  have hd : HasDerivAt (fun x => (Real.sqrt (x^2+2))^3/3) (x*(Real.sqrt (x^2+2))) x := by
    apply (ddiv (derivativeThreeHalves (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ))) hp) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
    norm_num <;> ring
  dsimp only
  rw [hd.deriv,← Real.sqrt_sq (show 0 ≤ x^2+1 by nlinarith [hx.1])]
  congr 1
  rw [mul_pow,Real.sq_sqrt hp.le]
  ring

theorem speed174Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-u) (x^2-1) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem speed174 :
    (∫ t in (2)..(4), t^2-1) = 50/3 := by
  rw [primitive (fun u => u^3/3-u) (fun t => t^2-1) (by fun_prop) (speed174Primitive ) (2) (4)]
  norm_num <;> ring

theorem exercise174 :
    arc (fun x => (Real.sqrt (x^2-2))^3/3) 2 4 = 50/3 := by
  rw [← speed174]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (2:ℝ) ≤ 4)
  intro x hx
  have hp : 0 < x^2-2 := by nlinarith [hx.1]
  have hd : HasDerivAt (fun x => (Real.sqrt (x^2-2))^3/3) (x*(Real.sqrt (x^2-2))) x := by
    apply (ddiv (derivativeThreeHalves (dsub (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ))) hp) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
    norm_num <;> ring
  dsimp only
  rw [hd.deriv,← Real.sqrt_sq (show 0 ≤ x^2-1 by nlinarith [hx.1])]
  congr 1
  rw [mul_pow,Real.sq_sqrt hp.le]
  ring

theorem speed179Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3+u) (3*x^2+1) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 3) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem speed179 :
    (∫ t in (0)..(2), 3*t^2+1) = 10 := by
  rw [primitive (fun u => u^3+u) (fun t => 3*t^2+1) (by fun_prop) (speed179Primitive ) (0) (2)]
  norm_num <;> ring

theorem exercise179 :
    arc (fun x => (Real.sqrt (9*x^2+6))^3/27) 0 2 = 10 := by
  rw [← speed179]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 2)
  intro x hx
  have hp : 0 < 9*x^2+6 := by nlinarith [hx.1]
  have hd : HasDerivAt (fun x => (Real.sqrt (9*x^2+6))^3/27) (x*(Real.sqrt (9*x^2+6))) x := by
    apply (ddiv (derivativeThreeHalves (dadd (dmul (hasDerivAt_const x (9 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (6 : ℝ))) hp) (hasDerivAt_const x (27 : ℝ)) (by norm_num)).congr_deriv
    norm_num <;> ring
  dsimp only
  rw [hd.deriv,← Real.sqrt_sq (show 0 ≤ 3*x^2+1 by nlinarith [hx.1])]
  congr 1
  rw [mul_pow,Real.sq_sqrt hp.le]
  ring

theorem speed186Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3/3+u) (2*x^2+1) (x) := by
  apply (dadd (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem speed186 :
    (∫ t in (1)..(3), 2*t^2+1) = 58/3 := by
  rw [primitive (fun u => 2*u^3/3+u) (fun t => 2*t^2+1) (by fun_prop) (speed186Primitive ) (1) (3)]
  norm_num <;> ring

theorem exercise186 :
    arc (fun x => 2*(Real.sqrt (x^2+1))^3/3) 1 3 = 58/3 := by
  rw [← speed186]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1:ℝ) ≤ 3)
  intro x hx
  have hp : 0 < x^2+1 := by nlinarith [hx.1]
  have hd : HasDerivAt (fun x => 2*(Real.sqrt (x^2+1))^3/3) (2*x*(Real.sqrt (x^2+1))) x := by
    apply (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (derivativeThreeHalves (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (1 : ℝ))) hp)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
    norm_num <;> ring
  dsimp only
  rw [hd.deriv,← Real.sqrt_sq (show 0 ≤ 2*x^2+1 by nlinarith [hx.1])]
  congr 1
  rw [mul_pow,Real.sq_sqrt hp.le]
  ring

theorem distance176 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u^3/3-1/(4*u)) (x^2+1/(4*x^2)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by positivity)) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise176 :
    arc (fun x => x^3/3+1/(4*x)) 1 3 = 53/6 := by
  rw [exercise176Integral]
  have hp : ∀ x ∈ Icc (1:ℝ) 3, 0 < x := by intro x hx; linarith [hx.1]
  have he : (∫ x in (1:ℝ)..3, Real.sqrt (1+(x^2-1/(4*x^2))^2)) =
      ∫ x in (1:ℝ)..3, x^2+1/(4*x^2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    have hu := hp x ⟨hx.1.le,hx.2.le⟩
    rw [show 1+(x^2-1/(4*x^2))^2 = (x^2+1/(4*x^2))^2 by field_simp <;> ring,
      Real.sqrt_sq (by positivity)]
  rw [he,evaluate (fun x => x^3/3-1/(4*x)) (fun x => x^2+1/(4*x^2)) 1 3 (by norm_num)
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (fun x hx => distance176 x (hp x ⟨hx.1.le,hx.2.le⟩))]
  norm_num

theorem distance177 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u^4/4-1/(8*u^2)) (x^3+1/(4*x^3)) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by positivity)) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (8 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise177 :
    arc (fun x => x^4/4+1/(8*x^2)) 1 2 = 123/32 := by
  rw [exercise177Integral]
  have hp : ∀ x ∈ Icc (1:ℝ) 2, 0 < x := by intro x hx; linarith [hx.1]
  have he : (∫ x in (1:ℝ)..2, Real.sqrt (1+(x^3-1/(4*x^3))^2)) =
      ∫ x in (1:ℝ)..2, x^3+1/(4*x^3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    have hu := hp x ⟨hx.1.le,hx.2.le⟩
    rw [show 1+(x^3-1/(4*x^3))^2 = (x^3+1/(4*x^3))^2 by field_simp <;> ring,
      Real.sqrt_sq (by positivity)]
  rw [he,evaluate (fun x => x^4/4-1/(8*x^2)) (fun x => x^3+1/(4*x^3)) 1 2 (by norm_num)
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (fun x hx => distance177 x (hp x ⟨hx.1.le,hx.2.le⟩))]
  norm_num

theorem distance178 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 2*(Real.sqrt u)^3/3+(Real.sqrt u)/2) ((Real.sqrt x)+1/(4*(Real.sqrt x))) (x) := by
  apply (dadd (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx.ne') 3)) (hasDerivAt_const x (3 : ℝ)) (by positivity)) (ddiv (Real.hasDerivAt_sqrt hx.ne') (hasDerivAt_const x (2 : ℝ)) (by positivity))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise178 :
    arc (fun x => 2*(Real.sqrt x)^3/3-(Real.sqrt x)/2) 1 4 = 31/6 := by
  rw [exercise178Integral]
  have hp : ∀ x ∈ Icc (1:ℝ) 4, 0 < x := by intro x hx; linarith [hx.1]
  have he : (∫ x in (1:ℝ)..4, Real.sqrt (1+((Real.sqrt x)-1/(4*(Real.sqrt x)))^2)) =
      ∫ x in (1:ℝ)..4, (Real.sqrt x)+1/(4*(Real.sqrt x)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    have hu := hp x ⟨hx.1.le,hx.2.le⟩
    rw [show 1+((Real.sqrt x)-1/(4*(Real.sqrt x)))^2 = ((Real.sqrt x)+1/(4*(Real.sqrt x)))^2 by field_simp <;> ring,
      Real.sqrt_sq (by positivity)]
  rw [he,evaluate (fun x => 2*(Real.sqrt x)^3/3+(Real.sqrt x)/2) (fun x => (Real.sqrt x)+1/(4*(Real.sqrt x))) 1 4 (by norm_num)
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (by fun_prop (disch := intro x hx; have := hp x hx; positivity))
    (fun x hx => distance178 x (hp x ⟨hx.1.le,hx.2.le⟩))]
  norm_num [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

theorem exercise182 :
    arc (fun x => (Real.exp x+Real.exp (-x))/2) (-1) 1 = Real.exp 1-Real.exp (-1) := by
  rw [exercise182Integral]
  have he (x : ℝ) : Real.sqrt (1+((Real.exp x-Real.exp (-x))/2)^2) =
      (Real.exp x+Real.exp (-x))/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith [show Real.exp x*Real.exp (-x) = 1 by rw [← Real.exp_add]; simp]
  simp_rw [he]
  have hd (x : ℝ) : HasDerivAt (fun t => (Real.exp t-Real.exp (-t))/2)
      ((Real.exp x+Real.exp (-x))/2) x := by
    apply (ddiv (dsub (Real.hasDerivAt_exp x) (hasDerivAt_id' x).neg.exp)
      (hasDerivAt_const x (2:ℝ)) (by norm_num)).congr_deriv
    simp only [Pi.neg_apply] <;> ring
  rw [primitive _ _ (by fun_prop) hd,neg_neg]
  ring


/-- The anchor reaches a depth of 23 feet at the upper limit used in 210. -/
theorem exercise210Depth :
    24*Real.exp (-(2*Real.log 24)/2)-24 = -23 := by
  rw [show -(2*Real.log 24)/2 = -Real.log 24 by ring,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

/-- Two arches of the rope, split at the cusp at x = 5. Each arch uses its
local coordinate measured from the preceding support. -/
theorem exercise211 :
    2*arc (fun x => 5*Real.sin (π*x/5)) 0 5 =
    2*(∫ x in (0:ℝ)..5, Real.sqrt (1+(π*Real.cos (π*x/5))^2)) := by
  congr 1
  apply law5 _ (fun x => π*Real.cos (π*x/5)) 0 5 (by norm_num)
  intro x _
  apply (dmul (hasDerivAt_const x (5:ℝ)) (ddiv (dmul (hasDerivAt_const x π)
    (hasDerivAt_id' x)) (hasDerivAt_const x (5:ℝ)) (by norm_num)).sin).congr_deriv
  ring

theorem exercise211Period (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 5) :
    5*|Real.sin (π*(x+5)/5)| = 5*Real.sin (π*x/5) := by
  have h : 0 < Real.sin (π*x/5) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := hx.1; positivity)
      (by nlinarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos])
  rw [show π*(x+5)/5 = π*x/5+π by ring,Real.sin_add_pi,abs_neg,abs_of_pos h]

def cosecantPrimitive (x : ℝ) := Real.log (1-Real.cos x)-Real.log (Real.sin x)

theorem exercise212 :
    arc (fun x => Real.log (Real.sin x)) (π/4) (3*π/4) =
      cosecantPrimitive (3*π/4)-cosecantPrimitive (π/4) := by
  have hab : π/4 ≤ 3*π/4 := by linarith [Real.pi_pos]
  have hs (x : ℝ) (hx : x ∈ Icc (π/4) (3*π/4)) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1,Real.pi_pos])
      (by linarith [hx.2,Real.pi_pos])
  have hc (x : ℝ) (hx : x ∈ Icc (π/4) (3*π/4)) : 0 < 1-Real.cos x := by
    nlinarith [Real.sin_sq_add_cos_sq x,sq_pos_of_pos (hs x hx)]
  have he : arc (fun x => Real.log (Real.sin x)) (π/4) (3*π/4) =
      ∫ x in π/4..3*π/4, 1/Real.sin x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro x hx
    dsimp only
    have hu := hs x ⟨hx.1.le,hx.2.le⟩
    rw [((Real.hasDerivAt_sin x).log hu.ne').deriv,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [he]
  apply evaluate _ _ _ _ hab
  · unfold cosecantPrimitive
    apply ContinuousOn.sub
    · exact (continuous_const.sub Real.continuous_cos).continuousOn.log (fun x hx => (hc x hx).ne')
    · exact Real.continuous_sin.continuousOn.log (fun x hx => (hs x hx).ne')
  · exact continuousOn_const.div Real.continuous_sin.continuousOn (fun x hx => (hs x hx).ne')
  intro x hx
  have hp := hs x ⟨hx.1.le,hx.2.le⟩
  have hq := hc x ⟨hx.1.le,hx.2.le⟩
  apply (dsub ((dsub (hasDerivAt_const x (1:ℝ)) (Real.hasDerivAt_cos x)).log hq.ne')
    ((Real.hasDerivAt_sin x).log hp.ne')).congr_deriv
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- The tangent to the speed function touches it at exactly one slope. -/
theorem strictSupport (m z : ℝ) (h : z ≠ m) :
    1+m*z < Real.sqrt (1+m^2)*Real.sqrt (1+z^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  have ht := Real.sqrt_nonneg ((1+m^2)*(1+z^2))
  have hs := Real.sq_sqrt (show 0 ≤ (1+m^2)*(1+z^2) by positivity)
  have he : (1+m*z)^2 < (Real.sqrt ((1+m^2)*(1+z^2)))^2 := by
    rw [hs]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  nlinarith

theorem support (m z : ℝ) : 1+m*z ≤ Real.sqrt (1+m^2)*Real.sqrt (1+z^2) := by
  by_cases h : z = m
  · subst z
    rw [← sq (Real.sqrt (1+m^2)),Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  exact (strictSupport m z h).le

/-- A nonconstant slope makes the curve strictly longer than its chord. -/
theorem chordComparison (a b m : ℝ) (d : ℝ → ℝ) (hab : a < b)
    (hc : ContinuousOn d (Icc a b)) (hn : d a ≠ m)
    (he : (∫ x in a..b, d x) = m*(b-a)) :
    (b-a)*Real.sqrt (1+m^2) < ∫ x in a..b, Real.sqrt (1+(d x)^2) := by
  have hlt : (∫ x in a..b, 1+m*d x) <
      ∫ x in a..b, Real.sqrt (1+m^2)*Real.sqrt (1+(d x)^2) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (by fun_prop) (by fun_prop)
    · exact fun x _ => support m (d x)
    · exact ⟨a,⟨le_rfl,hab.le⟩,strictSupport m (d a) hn⟩
  have hm : ContinuousOn (fun x => m*d x) (Icc a b) := by fun_prop
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hm.intervalIntegrable_of_Icc hab.le),intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_const_mul,he,intervalIntegral.integral_const_mul] at hlt
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (1+m^2))
  rw [show Real.sqrt (1+m^2)*((b-a)*Real.sqrt (1+m^2)) =
    (b-a)*1+m*(m*(b-a)) by
      rw [mul_left_comm,← sq,Real.sq_sqrt (by positivity)]
      ring]
  exact hlt

theorem exercise214 (b : ℝ) (hb : 0 < b) :
    arc (fun y => b*y) 0 b < arc (fun y => y^2) 0 b := by
  have h (x : ℝ) : HasDerivAt (fun t => b*t) b x := by
    apply (dmul (hasDerivAt_const x b) (hasDerivAt_id' x)).congr_deriv
    ring
  rw [law5 _ (fun _ => b) 0 b hb.le (fun x _ => h x),
    law5 _ (fun x => 2*x) 0 b hb.le (fun x _ => exercise184Derivative x),
    intervalIntegral.integral_const,smul_eq_mul]
  apply chordComparison 0 b b (fun x => 2*x) hb (by fun_prop) (by linarith)
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

theorem reciprocalPrimitive (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, -1/x^2) = 1/b-1/a := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  apply evaluate (fun x => 1/x) (fun x => -1/x^2) _ _ hab
  · exact continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne')
  · exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => show x^2 ≠ 0 from pow_ne_zero 2 (hp x hx).ne')
  intro x hx
  exact exercise216HyperbolaDerivative x (ha.trans hx.1)

theorem exercise216 :
    arc (fun x => (3-x)/2) 1 2 < arc (fun x => 1/x) 1 2 := by
  rw [exercise216Line,exercise216Hyperbola,intervalIntegral.integral_const,smul_eq_mul]
  apply chordComparison 1 2 (-1/2) (fun x => -1/x^2) (by norm_num) _ (by norm_num)
  · rw [reciprocalPrimitive _ _ (by norm_num) (by norm_num)]
    norm_num
  · exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => show x^2 ≠ 0 from pow_ne_zero 2 (ne_of_gt (by linarith [hx.1] : 0 < x)))


/-- Gabriel's horn truncated at the abscissa b. -/
theorem exercise217Volume (b : ℝ) (hb : 1 ≤ b) :
    washers (fun x => 1/x) (fun _ => 0) 1 b = π*(1-1/b) := by
  have he := reciprocalPrimitive 1 b (by norm_num) hb
  simp only [neg_div,intervalIntegral.integral_neg,div_one] at he
  rw [washers]
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,div_pow,one_pow]
  congr 1
  linarith

theorem exercise217Area (b : ℝ) (hb : 1 ≤ b) :
    Real.log b ≤ surface (fun x => 1/x) (fun x => 1/x) 1 b := by
  have hp (x : ℝ) (hx : x ∈ Icc 1 b) : 0 < x := by linarith [hx.1]
  have hc : ContinuousOn (fun x => 1/x) (Icc 1 b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne')
  have hd : ContinuousOn (fun x => -1/x^2) (Icc 1 b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => show x^2 ≠ 0 from pow_ne_zero 2 (hp x hx).ne')
  have hf : ContinuousOn (fun x => 1/x*Real.sqrt (1+(-1/x^2)^2)) (Icc 1 b) := by fun_prop
  have hi : (∫ x in (1:ℝ)..b, 1/x) ≤ ∫ x in (1:ℝ)..b, 1/x*Real.sqrt (1+(-1/x^2)^2) := by
    apply intervalIntegral.integral_mono_on hb (hc.intervalIntegrable_of_Icc hb)
      (hf.intervalIntegrable_of_Icc hb)
    intro x hx
    apply le_mul_of_one_le_right (by have := hp x hx; positivity)
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (-1/x^2)])
  rw [integral_one_div_of_pos (by norm_num) (by linarith),div_one] at hi
  rw [law6 _ _ (fun x => -1/x^2) 1 b hb
    (fun x hx => exercise216HyperbolaDerivative x (by linarith [hx.1]))]
  exact hi.trans (le_mul_of_one_le_left ((Real.log_nonneg hb).trans hi)
    (by linarith [Real.pi_gt_three]))

theorem exercise217 :
    Tendsto (fun b => washers (fun x => 1/x) (fun _ => 0) 1 b) atTop (𝓝 π) ∧
    Tendsto (fun b => surface (fun x => 1/x) (fun x => 1/x) 1 b) atTop atTop := by
  constructor
  · have ht : Tendsto (fun b : ℝ => π*(1-1/b)) atTop (𝓝 (π*(1-0))) := by
      simp only [one_div]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_inv_atTop_zero)
    rw [sub_zero,mul_one] at ht
    apply ht.congr'
    exact (eventually_ge_atTop (1:ℝ)).mono fun b hb => (exercise217Volume b hb).symm
  · exact tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (1:ℝ)).mono fun b hb => exercise217Area b hb) Real.tendsto_log_atTop

/-- The derivative of the unit tangent's vertical component. -/
theorem normalizedSlope {u : ℝ → ℝ} {a x : ℝ} (hd : HasDerivAt u a x) :
    HasDerivAt (fun t => u t/Real.sqrt (1+(u t)^2))
      (a/(Real.sqrt (1+(u x)^2))^3) x := by
  have hp : 0 < 1+(u x)^2 := by positivity
  apply (ddiv hd ((dadd (hasDerivAt_const x (1:ℝ)) (dpow hd 2)).sqrt hp.ne')
    (Real.sqrt_pos.mpr hp).ne').congr_deriv
  have h := Real.sqrt_pos.mpr hp
  calc
    _ = a*((Real.sqrt (1+(u x)^2))^2-(u x)^2)/(Real.sqrt (1+(u x)^2))^3 := by
      norm_num <;> field_simp <;> ring
    _ = _ := by rw [Real.sq_sqrt hp.le]; ring

/-- A convex graph is shorter than a lower graph joining the same endpoints,
if their terminal slopes differ. The auxiliary derivative integrates to zero. -/
theorem convexArc (f g u v w : ℝ → ℝ)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hf : ∀ x, HasDerivAt f (u x) x) (hg : ∀ x, HasDerivAt g (v x) x)
    (hd : ∀ x, HasDerivAt u (w x) x) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hfg : ∀ x ∈ Ioc (0:ℝ) 1, g x ≤ f x)
    (hw' : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ w x) (hne : v 1 ≠ u 1) :
    arc f 0 1 < arc g 0 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let F := fun x => (g x-f x)*(u x/Real.sqrt (1+(u x)^2))
  let D := fun x => (v x-u x)*(u x/Real.sqrt (1+(u x)^2)) +
    (g x-f x)*(w x/(Real.sqrt (1+(u x)^2))^3)
  have hc : Continuous D := by unfold D; fun_prop (disch := intro x; positivity)
  have hD (x : ℝ) : HasDerivAt F (D x) x :=
    dmul (dsub (hg x) (hf x)) (normalizedSlope (hd x))
  have hz : (∫ x in (0:ℝ)..1, D x) = 0 := by
    rw [primitive F D hc hD]
    simp [F,h0,h1]
  have ha : Continuous (fun x => Real.sqrt (1+(u x)^2)) := by fun_prop
  rw [law5 f u 0 1 (by norm_num) (fun x _ => hf x),law5 g v 0 1 (by norm_num)
    (fun x _ => hg x)]
  calc
    _ = ∫ x in (0:ℝ)..1, Real.sqrt (1+(u x)^2)+D x := by
      rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        hz,add_zero]
    _ < _ := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) (ha.add hc).continuousOn (by fun_prop)
      · intro x hx
        have hp : 0 < Real.sqrt (1+(u x)^2) := by positivity
        have hs := support (u x) (v x)
        have hn : (g x-f x)*(w x/(Real.sqrt (1+(u x)^2))^3) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfg x hx))
            (div_nonneg (hw' x hx) (by positivity))
        simp only [Pi.add_apply, D]
        apply le_trans (b := Real.sqrt (1+(u x)^2) +
          (v x-u x)*(u x/Real.sqrt (1+(u x)^2))) (by linarith)
        rw [← mul_div_assoc,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+(u x)^2)]
      · refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
        have hs := strictSupport (u 1) (v 1) hne
        have hp : 0 < Real.sqrt (1+(u 1)^2) := by positivity
        simp only [Pi.add_apply, D]
        rw [h1,sub_self,zero_mul,add_zero,← mul_div_assoc,
          add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hp]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+(u 1)^2)]

theorem exercise213Ordering :
    arc (fun x => x^2) 0 1 < arc (fun x => x^6) 0 1 ∧
    arc (fun x => x^6) 0 1 < arc (fun x => x^10) 0 1 := by
  constructor
  · apply convexArc _ _ (fun x => 2*x) (fun x => 6*x^5) (fun _ => 2)
      (by fun_prop) (by fun_prop) (by fun_prop)
      exercise213SquareDerivative exercise213SixthDerivative
    · intro x
      apply (dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x)).congr_deriv
      ring
    · norm_num
    · norm_num
    · intro x hx
      have hu := mul_le_mul_of_nonneg_left hx.2 hx.1.le
      have hh : x^2 ≤ 1 := by nlinarith [hx.2]
      have h4 : x^4 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg x)]
    · intro x _
      norm_num
    · norm_num
  · apply convexArc _ _ (fun x => 6*x^5) (fun x => 10*x^9) (fun x => 30*x^4)
      (by fun_prop) (by fun_prop) (by fun_prop)
      exercise213SixthDerivative exercise213Derivative
    · intro x
      apply (dmul (hasDerivAt_const x (6:ℝ)) (dpow (hasDerivAt_id' x) 5)).congr_deriv
      norm_num <;> ring
    · norm_num
    · norm_num
    · intro x hx
      have hu := mul_le_mul_of_nonneg_left hx.2 hx.1.le
      have hh : x^2 ≤ 1 := by nlinarith [hx.2]
      have h4 : x^4 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ x^6)]
    · intro x _
      positivity
    · norm_num


end PhysicsDegree.IntegralApplications.Solids
end
