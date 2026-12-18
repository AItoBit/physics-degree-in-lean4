import Std

/-! # Phonons -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter04

/-- Uniform translation leaves the nearest-neighbor spring force invariant. -/
theorem acousticTranslation (k l x r d : Rat) :
    k*((l+d) - 2*(x+d) + (r+d)) = k*(l - 2*x + r) := by grind

/-- Chapter PDF p. 2, Eq. (4.2). With three sites and periodic
boundaries, internal spring forces conserve total momentum. -/
theorem periodicForceSum (k x y z : Rat) :
    k*(y+z-2*x) + k*(z+x-2*y) + k*(x+y-2*z) = 0 := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter04
