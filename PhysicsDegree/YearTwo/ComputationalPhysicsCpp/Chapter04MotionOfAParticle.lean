import Std

/-! # Motion of a Particle -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter04

/-- Velocity update under two consecutive constant accelerations. -/
theorem velocitySteps (v h a b : Rat) :
    (v+h*a)+h*b = v+h*(a+b) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter04
