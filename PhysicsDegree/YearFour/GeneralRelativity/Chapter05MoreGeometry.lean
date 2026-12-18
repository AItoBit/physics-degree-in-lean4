import Std

/-! # More Geometry -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter05

/-- The commutator of two scalar vector fields reverses sign under exchange. -/
theorem bracketSwap (x y dx dy : Rat) :
    x*dy - y*dx = -(y*dx - x*dy) := by grind

/-- The scalar Lie bracket obeys the Leibniz rule in its second slot. -/
theorem bracketLeibniz (x y f dx dy df : Rat) :
    x*(df*y+f*dy) - f*y*dx = f*(x*dy-y*dx) + x*df*y := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter05
