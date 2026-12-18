import Std

/-! # Kinematics -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter02

/-- Second position difference for constant acceleration, doubled positions. -/
theorem secondDifference (a v t h : Rat) :
    (a*(t+h)^2+2*v*(t+h))-2*(a*t^2+2*v*t)+(a*(t-h)^2+2*v*(t-h)) = 2*a*h^2 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter02
