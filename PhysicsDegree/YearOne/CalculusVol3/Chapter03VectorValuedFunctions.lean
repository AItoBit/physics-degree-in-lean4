import Std

/-! # Vector Valued Functions -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter03

/-- The first component of an affine trajectory has constant velocity. -/
theorem lineIncrement (x v t h : Rat) :
    (x+v*(t+h))-(x+v*t)=v*h := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter03
