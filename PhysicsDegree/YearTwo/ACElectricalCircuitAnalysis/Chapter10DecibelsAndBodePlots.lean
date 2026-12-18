import Std

/-! # Decibels and Bode Plots -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter10

/-- A straight Bode segment has constant increments per decade. -/
theorem decadeIncrement (g slope n : Rat) :
    (g+slope*(n+1))-(g+slope*n)=slope := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter10
