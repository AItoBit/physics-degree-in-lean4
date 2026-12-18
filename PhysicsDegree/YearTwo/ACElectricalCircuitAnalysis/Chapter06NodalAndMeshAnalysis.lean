import Std

/-! # Nodal and Mesh Analysis -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter06

/-- The shared branch drops out of the sum of mesh voltages. -/
theorem meshCancellation (r i j a b : Rat) :
    (a+r*(i-j))+(b+r*(j-i)) = a+b := by grind

/-- Elimination of the second mesh current by the determinant method. (Topic reference, chapter PDF p. 1.) -/
theorem meshElimination (a b c x y v w : Rat) :
    a*x-b*y=v → c*y-b*x=w → (a*c-b^2)*x=c*v+b*w := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter06
