import Std

/-! # Classical Thermodynamics -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter04

/-- At fixed temperature the Helmholtz free energy difference separates into two terms. -/
theorem helmholtzDifference (u v t s r : Rat) :
    (v - t*r) - (u - t*s) = (v-u) - t*(r-s) := by grind

/-- Chapter PDF pp. 21-22. For a simple compressible system the
Legendre transform to Helmholtz energy cancels the entropy variation. -/
theorem helmholtzVariation (dU t dS p dV s dT : Rat)
    (firstLaw : dU = t*dS - p*dV) :
    dU - (t*dS + s*dT) = -p*dV - s*dT := by grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter04
