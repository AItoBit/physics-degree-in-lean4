import Std

/-! # Applications of Derivatives

The [Mathlib library](../../../RealAnalysis/Applications.lean) develops the real calculus results.
The [chapter index](../../../docs/coverage/Applications.md) links the source to proofs.
-/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter04

/-- A translated upward parabola attains its minimum at the vertex. -/
theorem vertexMinimum (x a b : Rat) :
    b ≤ (x-a)^2 + b := by
  have sq : 0 ≤ (x-a)^2 := by
    rcases Rat.nonneg_total (x-a) with h | h
    · exact Rat.pow_nonneg h
    · have h' : 0 ≤ (-(x-a))^2 := Rat.pow_nonneg h
      rw [show (-(x-a))^2 = (x-a)^2 by grind] at h'
      exact h'
  grind

/-- For fixed semiperimeter the square maximizes area. -/
theorem maximumRectangle (x y : Rat)
    : 4*x*y ≤ (x+y)^2 := by
  have h := vertexMinimum x y 0
  rw [show (x+y)^2 = 4*x*y + ((x-y)^2 + 0) by grind]
  grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter04
