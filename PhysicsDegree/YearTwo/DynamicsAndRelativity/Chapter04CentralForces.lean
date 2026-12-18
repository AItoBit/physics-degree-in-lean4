import Std

/-! # Central Forces -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter04

/-- The planar torque of a radial force vanishes. -/
theorem radialTorque (x y k : Rat) :
    x*(k*y)-y*(k*x)=0 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter04
