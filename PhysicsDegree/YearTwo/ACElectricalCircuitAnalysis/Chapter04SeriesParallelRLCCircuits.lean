import Std

/-! # Series Parallel RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter04

/-- Series resistor feeding two parallel branches, using branch currents. -/
theorem supplyDrop (r v i j : Rat) :
    r*(i+j)+v = r*i+r*j+v := by grind

/-- Equal branch voltage determines the current divider relation without division. (Topic reference, chapter PDF p. 1.) -/
theorem parallelCurrentDivision (r s i j : Rat) :
    r*i=s*j → (r+s)*i=s*(i+j) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter04
