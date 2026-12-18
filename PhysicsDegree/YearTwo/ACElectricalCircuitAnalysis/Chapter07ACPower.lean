import Std

/-! # AC Power -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter07

/-- Power triangle for voltage on the real axis. -/
theorem powerTriangle (v x y : Rat) :
    (v*x)^2+(-v*y)^2 = v^2*(x^2+y^2) := by grind

/-- Reactive compensation changes squared apparent power by a term independent of active power. (Topic reference, chapter PDF p. 1.) -/
theorem powerFactorCorrection (p q c : Rat) :
    p^2+(q-c)^2-(p^2+q^2)=c*(c-2*q) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter07
