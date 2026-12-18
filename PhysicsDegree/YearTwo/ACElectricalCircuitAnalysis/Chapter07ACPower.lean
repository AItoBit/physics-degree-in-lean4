import Std

/-! # AC Power -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter07

/-- Power triangle for voltage on the real axis. -/
theorem powerTriangle (v x y : Rat) :
    (v*x)^2+(-v*y)^2 = v^2*(x^2+y^2) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter07
