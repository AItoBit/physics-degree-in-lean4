import Std

/-! # Integration -/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05

/-- A constant-height rectangle sum is additive across adjacent intervals. -/
theorem rectangleSplit (a b c h : Rat) :
    h*(b-a) + h*(c-b) = h*(c-a) := by grind

/-- Bisecting every cell leaves a constant integrand's rectangle sum invariant. -/
theorem rectangleRefinement (h w n : Rat)
    : (2*n)*h*w = n*h*(2*w) := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05
