import Std

/-! # Waves -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter04

/-- Phase of a travelling wave is invariant along a ray when ω = k c. -/
theorem travellingPhase (x t dt k c : Rat) :
    k*(x+c*dt) - (k*c)*(t+dt) = k*x - (k*c)*t := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter04
