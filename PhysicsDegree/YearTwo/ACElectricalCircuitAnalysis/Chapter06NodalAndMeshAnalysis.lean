import Std

/-! # Nodal and Mesh Analysis -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter06

/-- The shared branch drops out of the sum of mesh voltages. -/
theorem meshCancellation (r i j a b : Rat) :
    (a+r*(i-j))+(b+r*(j-i)) = a+b := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter06
