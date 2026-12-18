import Std

/-! # The Schwarzschild Solution and Black Holes -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter07

/-- Schwarzschild radius is a zero of the denominator-cleared lapse squared. -/
theorem horizon (g m r : Rat) : r - 2*g*m = 0 ↔ r = 2*g*m := by grind

/-- In geometric units the area factor of the Schwarzschild horizon
is quadratic in the mass. -/
theorem horizonArea (m r piValue : Rat) (h : r = 2*m) :
    4*piValue*r^2 = 16*piValue*m^2 := by rw [h]; grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter07
