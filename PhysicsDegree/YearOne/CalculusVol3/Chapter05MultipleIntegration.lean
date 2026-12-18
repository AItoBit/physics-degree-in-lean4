import Std

/-! # Multiple Integration -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter05

/-- A two-by-two quadrature sum is independent of summation order. -/
theorem gridSumOrder (a b c d : Rat) :
    (a+b)+(c+d)=(a+c)+(b+d) := by grind

/-- The signed area of a transformed rectangle scales by the linear map's determinant. -/
theorem rectangleJacobian (a b c d w h : Rat)
    : (a*w)*(d*h)-(c*w)*(b*h)=(a*d-b*c)*(w*h) := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter05
