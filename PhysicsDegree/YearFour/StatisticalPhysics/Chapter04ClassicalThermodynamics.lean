import Std

/-! # Classical Thermodynamics -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter04

/-- At fixed temperature the Helmholtz free energy difference separates into two terms. -/
theorem helmholtzDifference (u v t s r : Rat) :
    (v - t*r) - (u - t*s) = (v-u) - t*(r-s) := by grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter04
