import Std

/-! # Motion of a Particle -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter04

/-- Velocity update under two consecutive constant accelerations. -/
theorem velocitySteps (v h a b : Rat) :
    (v+h*a)+h*b = v+h*(a+b) := by grind

/-- The position Verlet recurrence recovers the previous point under time reversal. (Topic reference, chapter PDF p. 4.) -/
theorem verletReversal (x y a h : Rat) :
    2*x-(2*x-y+a*h^2)+a*(-h)^2=y := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter04
