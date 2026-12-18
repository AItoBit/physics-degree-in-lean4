import Std

/-! # Critical Exponents -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter14

/-- Doubling the reduced temperature multiplies a quadratic scaling law by four. -/
theorem quadraticScaling (a t : Rat) :
    a*(2*t)^2=4*(a*t^2) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter14
