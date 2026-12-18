import Std

/-! # Resonance -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter08

/-- Series reactance vanishes at equal inductive and capacitive magnitudes. -/
theorem resonantMagnitude (r x : Rat) :
    r^2+(x-x)^2 = r^2 := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter08
