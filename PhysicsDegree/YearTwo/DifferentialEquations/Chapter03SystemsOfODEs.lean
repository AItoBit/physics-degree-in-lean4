import Std

/-! # Systems of ODEs -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter03

/-- The oscillator vector field is tangent to circles. -/
theorem oscillatorTangency (x y : Rat) :
    2*x*y+2*y*(-x)=0 := by grind

/-- The characteristic polynomial of a planar linear system uses its trace and determinant. (Topic reference, chapter PDF p. 22.) -/
theorem characteristicPolynomial (a b c d t : Rat) :
    (a-t)*(d-t)-b*c=t^2-(a+d)*t+(a*d-b*c) := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter03
