import Std

/-! # Turbulence -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter06

/-- Two symmetric velocity fluctuations add their variance to mean square speed. -/
theorem reynoldsPair (u v : Rat) :
    (u+v)^2 + (u-v)^2 = 2*(u^2 + v^2) := by grind

/-- Three samples with zero total fluctuation separate the mean and
fluctuating parts of the kinetic energy exactly. -/
theorem reynoldsTriple (u x y z : Rat) (h : x+y+z = 0) :
    (u+x)^2+(u+y)^2+(u+z)^2 = 3*u^2+x^2+y^2+z^2 := by
  calc
    _ = 3*u^2+x^2+y^2+z^2 + 2*u*(x+y+z) := by grind
    _ = _ := by rw [h]; grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter06
