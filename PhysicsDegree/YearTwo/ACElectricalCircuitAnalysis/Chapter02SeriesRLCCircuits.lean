import Std

/-! # Series RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter02

/-- Squared series impedance in terms of individual reactances. -/
theorem seriesImpedanceSquared (r l c : Rat) :
    r*r+(l-c)^2 = r^2+l^2+c^2-2*l*c := by grind

/-- The squared magnitude of the voltage drop factors into impedance and current squares. (Topic reference, chapter PDF p. 1.) -/
theorem complexOhmLaw (r x a b : Rat) :
    (r*a-x*b)^2+(x*a+r*b)^2=(r^2+x^2)*(a^2+b^2) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter02
