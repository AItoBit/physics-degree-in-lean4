import Std

/-! # Critical Exponents -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter14

/-- Doubling the reduced temperature multiplies a quadratic scaling law by four. -/
theorem quadraticScaling (a t : Rat) :
    a*(2*t)^2=4*(a*t^2) := by grind

/-- Eliminating the susceptibility exponent from the Rushbrooke and Widom identities. (Topic reference, chapter PDF p. 2.) -/
theorem scalingElimination (a b g d : Rat) :
    a+2*b+g=2 → g=b*(d-1) → a+b*(1+d)=2 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter14
