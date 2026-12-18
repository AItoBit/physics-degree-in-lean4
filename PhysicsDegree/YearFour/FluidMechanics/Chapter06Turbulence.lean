import Std

/-! # Turbulence -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter06

/-- Two symmetric velocity fluctuations add their variance to mean square speed. -/
theorem reynoldsPair (u v : Rat) :
    (u+v)^2 + (u-v)^2 = 2*(u^2 + v^2) := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter06
