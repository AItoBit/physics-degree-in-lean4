import Std

/-! # Particles in a Magnetic Field -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter01

/-- A perpendicular magnetic field supplies zero instantaneous planar power. -/
theorem magneticPower (q b vx vy : Rat) :
    vx*(q*vy*b) + vy*(-q*vx*b) = 0 := by grind

/-- Chapter PDF p. 1. In three dimensions the Lorentz power reduces
to the electric contribution, for either sign of the charge. -/
theorem lorentzPower (q x y z ex ey ez bx byMag bz : Rat) :
    x*(q*(ex+y*bz-z*byMag)) + y*(q*(ey+z*bx-x*bz)) +
    z*(q*(ez+x*byMag-y*bx)) = q*(x*ex + y*ey + z*ez) := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter01
