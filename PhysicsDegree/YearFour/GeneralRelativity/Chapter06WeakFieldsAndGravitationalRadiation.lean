import Std

/-! # Weak Fields and Gravitational Radiation -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter06

/-- Trace reversal is involutive on one component in four dimensions. -/
theorem traceReversal (twiceComponent metric trace : Rat) :
    (twiceComponent - metric*trace) - metric*(-trace) = twiceComponent := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter06
