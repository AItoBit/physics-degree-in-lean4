import Std

/-! # Electrostatics -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter07

/-- Two equal point charges with opposite displacement vectors cancel at the midpoint. -/
theorem midpointField (q k x : Rat) :
    k*q*x+k*q*(-x)=0 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter07
