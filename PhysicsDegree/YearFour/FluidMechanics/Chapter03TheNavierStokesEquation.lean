import Std

/-! # The Navier Stokes Equation -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter03

/-- The planar Poiseuille velocity profile has constant second difference. -/
theorem poiseuilleProfile (a r y h : Rat) :
    a*(r^2 - (y+h)^2) - 2*a*(r^2 - y^2) + a*(r^2 - (y-h)^2) =
    -2*a*h^2 := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter03
