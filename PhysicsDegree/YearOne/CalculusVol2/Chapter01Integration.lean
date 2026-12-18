import Std

/-! # Integration -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter01

/-- Splitting a linear trapezoid at the midpoint preserves twice its area. -/
theorem trapezoidRefinement (a b m w : Rat) (hm : 2*m = a+b) : w*(a+m) + w*(m+b) = (2*w)*(a+b) := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter01
