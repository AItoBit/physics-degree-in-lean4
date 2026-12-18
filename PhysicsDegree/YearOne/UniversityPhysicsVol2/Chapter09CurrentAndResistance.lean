import Std

/-! # Current and Resistance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter09

/-- Ohm's law converts electrical power to resistive heating. -/
theorem joulePower (i r v : Rat) (h : v=i*r) : v*i=i^2*r := by grind

/-- Charge transported through a wire equals charge density times swept volume. -/
theorem driftCharge (n q a v t : Rat)
    : (n*q*a*v)*t=n*q*(a*(v*t)) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter09
