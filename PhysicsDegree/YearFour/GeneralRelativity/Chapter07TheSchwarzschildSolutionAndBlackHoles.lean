import Std

/-! # The Schwarzschild Solution and Black Holes -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter07

/-- Schwarzschild radius is a zero of the denominator-cleared lapse squared. -/
theorem horizon (g m r : Rat) : r - 2*g*m = 0 ↔ r = 2*g*m := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter07
