import Std

/-! # The Motion of Rigid Bodies -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter03

/-- Parallel-axis identity for equal point masses at signed coordinates ±r. -/
theorem parallelAxisPair (m r d : Rat) :
    m*(r+d)*(r+d) + m*(-r+d)*(-r+d) = 2*m*r*r + 2*m*d*d := by grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter03
