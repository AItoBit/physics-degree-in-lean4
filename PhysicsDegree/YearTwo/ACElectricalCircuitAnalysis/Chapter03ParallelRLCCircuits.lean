import Std

/-! # Parallel RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter03

/-- Opposite branch susceptances cancel in parallel. -/
theorem parallelCancellation (g b : Rat) :
    g + b + (-b) = g := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter03
