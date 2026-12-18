import Std

/-! # Fouriers equation for heat conduction -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter09

/-- An affine temperature profile is stationary for the discrete heat equation. -/
theorem affineSteadyState (slope offset x h : Rat) :
    (slope*(x+h)+offset) - 2*(slope*x+offset) + (slope*(x-h)+offset) = 0 := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter09
