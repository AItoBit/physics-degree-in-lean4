import Std

/-! # Series RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter02

/-- Squared series impedance in terms of individual reactances. -/
theorem seriesImpedanceSquared (r l c : Rat) :
    r*r+(l-c)^2 = r^2+l^2+c^2-2*l*c := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter02
