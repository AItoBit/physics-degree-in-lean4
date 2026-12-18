import Std

/-! # Rational Approximation -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter09

/-- Clearing the denominator yields the exact residual for the linear
geometric approximation to 1 / (1 − x). -/
theorem geometricResidual (x : Rat) : 1 - (1-x)*(1+x) = x*x := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter09
