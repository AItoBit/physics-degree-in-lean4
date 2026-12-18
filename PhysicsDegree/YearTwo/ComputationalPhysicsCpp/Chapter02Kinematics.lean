import Std

/-! # Kinematics -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter02

/-- Second position difference for constant acceleration, doubled positions. -/
theorem secondDifference (a v t h : Rat) :
    (a*(t+h)^2+2*v*(t+h))-2*(a*t^2+2*v*t)+(a*(t-h)^2+2*v*(t-h)) = 2*a*h^2 := by grind

/-- Eliminating time from the constant acceleration formulas. (Topic reference, chapter PDF p. 1.) -/
theorem eliminateTime (v t a : Rat) :
    (v+a*t)^2-v^2=a*(2*v*t+a*t^2) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter02
