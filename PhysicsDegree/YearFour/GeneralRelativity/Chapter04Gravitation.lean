import Std

/-! # Gravitation -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter04

/-- Trace of the Einstein equation in four dimensions without cosmological term. -/
theorem tracedEquation (scalar coupling stressTrace : Rat)
    (h : scalar - 2*scalar = coupling*stressTrace) :
    scalar = -(coupling*stressTrace) := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter04
