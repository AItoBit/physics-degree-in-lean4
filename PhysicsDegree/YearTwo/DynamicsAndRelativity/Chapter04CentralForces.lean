import Std

/-! # Central Forces -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter04

/-- The planar torque of a radial force vanishes. -/
theorem radialTorque (x y k : Rat) :
    x*(k*y)-y*(k*x)=0 := by grind

/-- A radial velocity kick followed by free drift preserves specific angular momentum. (Topic reference, chapter PDF p. 1.) -/
theorem centralKick (x y u v h k : Rat) :
    (x+h*(u+k*x))*(v+k*y)-(y+h*(v+k*y))*(u+k*x)=x*v-y*u := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter04
