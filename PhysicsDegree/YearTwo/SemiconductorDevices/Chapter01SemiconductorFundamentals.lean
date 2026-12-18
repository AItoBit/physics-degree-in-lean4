import Std

/-! # Semiconductor Fundamentals -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter01

/-- Electron and hole contributions to drift current share a common electric field. -/
theorem driftCurrent (q n p u v e : Rat) :
    q*n*u*e+q*p*v*e=q*(n*u+p*v)*e := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter01
