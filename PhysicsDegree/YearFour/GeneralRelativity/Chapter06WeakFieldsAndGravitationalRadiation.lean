import Std

/-! # Weak Fields and Gravitational Radiation -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter06

/-- Trace reversal is involutive on one component in four dimensions. -/
theorem traceReversal (twiceComponent metric trace : Rat) :
    (twiceComponent - metric*trace) - metric*(-trace) = twiceComponent := by grind

/-- Chapter PDF p. 6, Eq. (6.20). Contracting the doubled reversed
components with the flat metric changes the sign of the trace. -/
theorem traceSign (t x y z tr : Rat) (h : tr = -t + x + y + z) :
    -(2*t + tr) + (2*x - tr) + (2*y - tr) + (2*z - tr) = -2*tr := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter06
