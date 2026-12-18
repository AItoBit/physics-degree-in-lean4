import Std

/-! # Integration

This module establishes finite rational identities. Real interval integrals,
the fundamental theorem, substitution and the indexed exercise proofs live
in the Mathlib project under RealAnalysis/Integration. See docs/coverage/Integration.md.
-/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05

/-- A constant-height rectangle sum is additive across adjacent intervals. -/
theorem rectangleSplit (a b c h : Rat) :
    h*(b-a) + h*(c-b) = h*(c-a) := by grind

/-- Bisecting every cell leaves a constant integrand's rectangle sum invariant. -/
theorem rectangleRefinement (h w n : Rat)
    : (2*n)*h*w = n*h*(2*w) := by grind

/-- Twice the signed trapezoid sum over an arbitrary ordered chain of endpoints.
    Section 5.1, PDF p. 2, motivates the use of finite sums.
    No monotonicity assumption is needed for the algebraic identity. -/
def twiceArea (f : Rat → Rat) (a : Rat) : List Rat → Rat
  | [] => 0
  | b :: rest => (b-a)*(f a + f b) + twiceArea f b rest

def endpoint (a : Rat) : List Rat → Rat
  | [] => a
  | b :: rest => endpoint b rest

/-- On every partition the trapezoid sum of an affine function telescopes
    to the difference of the doubled quadratic primitive. -/
theorem affineQuadrature (m c a : Rat) (xs : List Rat) :
    twiceArea (fun x => m*x+c) a xs =
      m*((endpoint a xs)^2-a^2)+2*c*(endpoint a xs-a) := by
  induction xs generalizing a with
  | nil => simp only [twiceArea, endpoint]; grind
  | cons b rest ih =>
    simp only [twiceArea, endpoint]
    rw [ih b]
    grind

theorem areaLinear (f g : Rat → Rat) (k a : Rat) (xs : List Rat) :
    twiceArea (fun x => f x + k*g x) a xs =
      twiceArea f a xs + k*twiceArea g a xs := by
  induction xs generalizing a with
  | nil => simp only [twiceArea]; grind
  | cons b rest ih =>
    simp only [twiceArea]
    rw [ih b]
    grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05
