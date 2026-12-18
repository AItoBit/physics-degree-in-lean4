import Std

/-! # Phase Transitions -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter05

/-- The zero-field quartic Landau free energy is even in the order parameter. -/
theorem landauSymmetry (a b m : Rat) :
    a*(-m)^2 + b*(-m)^4 = a*m^2 + b*m^4 := by grind

/-- Chapter PDF p. 37, Landau theory. Completing the square gives
the free energy gap to a nonzero stationary point of the quartic model. -/
theorem landauGap (a b m r : Rat) (stationary : a = -2*b*r^2) :
    (a*m^2+b*m^4) - (a*r^2+b*r^4) = b*(m^2-r^2)^2 := by
  rw [stationary]
  grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter05
