import Std

/-! # Gravitation -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter04

/-- Trace of the Einstein equation in four dimensions without cosmological term. -/
theorem tracedEquation (scalar coupling stressTrace : Rat)
    (h : scalar - 2*scalar = coupling*stressTrace) :
    scalar = -(coupling*stressTrace) := by grind

/-- Trace reversal isolates one Ricci component in four dimensions. -/
theorem ricciComponent (r g scalar k t tr : Rat)
    (fieldEq : 2*r - g*scalar = 2*k*t) (traceEq : scalar = -(k*tr)) :
    2*r = k*(2*t-g*tr) := by
  rw [traceEq] at fieldEq
  grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter04
