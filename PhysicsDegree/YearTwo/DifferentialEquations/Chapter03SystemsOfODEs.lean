import Std

/-! # Systems of ODEs -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter03

/-- The oscillator vector field is tangent to circles. -/
theorem oscillatorTangency (x y : Rat) :
    2*x*y+2*y*(-x)=0 := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter03
