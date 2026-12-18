import Std

/-! # Decibels and Bode Plots -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter10

/-- A straight Bode segment has constant increments per decade. -/
theorem decadeIncrement (g slope n : Rat) :
    (g+slope*(n+1))-(g+slope*n)=slope := by grind

/-- Difference of two asymptotes joined at the corner k. (Topic reference, chapter PDF p. 1.) -/
theorem cornerContinuity (g a b x k : Rat) :
    (g+a*(x-k))-(g+b*(x-k))=(a-b)*(x-k) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter10
