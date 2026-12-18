import Std

/-! # Phase Transitions -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter05

/-- The zero-field quartic Landau free energy is even in the order parameter. -/
theorem landauSymmetry (a b m : Rat) :
    a*(-m)^2 + b*(-m)^4 = a*m^2 + b*m^4 := by grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter05
