import Std

/-! # Multiple Integration -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter05

/-- A two-by-two quadrature sum is independent of summation order. -/
theorem gridSumOrder (a b c d : Rat) :
    (a+b)+(c+d)=(a+c)+(b+d) := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter05
