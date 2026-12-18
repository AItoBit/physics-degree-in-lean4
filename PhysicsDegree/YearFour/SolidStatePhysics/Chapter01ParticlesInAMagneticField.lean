import Std

/-! # Particles in a Magnetic Field -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter01

/-- A perpendicular magnetic field supplies zero instantaneous planar power. -/
theorem magneticPower (q b vx vy : Rat) :
    vx*(q*vy*b) + vy*(-q*vx*b) = 0 := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter01
