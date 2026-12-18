import Std

/-! # More Geometry -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter05

/-- The commutator of two scalar vector fields reverses sign under exchange. -/
theorem bracketSwap (x y dx dy : Rat) :
    x*dy - y*dx = -(y*dx - x*dy) := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter05
