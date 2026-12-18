import Std

/-! # Current and Resistance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter09

/-- Ohm's law converts electrical power to resistive heating. -/
theorem joulePower (i r v : Rat) (h : v=i*r) : v*i=i^2*r := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter09
