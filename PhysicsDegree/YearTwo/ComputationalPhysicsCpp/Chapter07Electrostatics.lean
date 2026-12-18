import Std

/-! # Electrostatics -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter07

/-- Two equal point charges with opposite displacement vectors cancel at the midpoint. -/
theorem midpointField (q k x : Rat) :
    k*q*x+k*q*(-x)=0 := by grind

/-- An oppositely charged pair responds only to the difference of inverse distances. (Topic reference, chapter PDF p. 2.) -/
theorem dipolePotential (q k u v : Rat) :
    k*q*u+k*(-q)*v=k*q*(u-v) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter07
