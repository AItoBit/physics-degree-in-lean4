import Std

/-! # Integration -/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05

/-- A constant-height rectangle sum is additive across adjacent intervals. -/
theorem rectangleSplit (a b c h : Rat) :
    h*(b-a) + h*(c-b) = h*(c-a) := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter05
