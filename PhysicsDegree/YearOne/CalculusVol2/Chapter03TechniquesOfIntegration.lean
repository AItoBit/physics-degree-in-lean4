import Std

/-! # Techniques of Integration -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter03

/-- Cleared numerator for splitting a rational function with two linear factors. -/
theorem partialFractions (x a b : Rat) :
    (x-a) - (x-b) = b-a := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter03
