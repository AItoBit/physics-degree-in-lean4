import Std

/-! # Series Parallel RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter04

/-- Series resistor feeding two parallel branches, using branch currents. -/
theorem supplyDrop (r v i j : Rat) :
    r*(i+j)+v = r*i+r*j+v := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter04
