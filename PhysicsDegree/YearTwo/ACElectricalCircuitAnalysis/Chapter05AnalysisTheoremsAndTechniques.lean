import Std

/-! # Analysis Theorems and Techniques -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter05

/-- Superposition for a linear two-source response. -/
theorem superposition (a b x y : Rat) :
    a*x+b*y = (a*x+b*0)+(a*0+b*y) := by grind

/-- The normalized power transfer deficit is a square. (Topic reference, chapter PDF p. 1.) -/
theorem matchedLoadGap (r s : Rat) :
    (r+s)^2-4*r*s=(r-s)^2 := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter05
