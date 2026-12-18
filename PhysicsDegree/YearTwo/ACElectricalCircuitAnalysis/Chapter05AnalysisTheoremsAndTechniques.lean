import Std

/-! # Analysis Theorems and Techniques -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter05

/-- Superposition for a linear two-source response. -/
theorem superposition (a b x y : Rat) :
    a*x+b*y = (a*x+b*0)+(a*0+b*y) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter05
