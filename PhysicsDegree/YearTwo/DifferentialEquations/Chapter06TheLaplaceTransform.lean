import Std

/-! # The Laplace transform -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter06

/-- Transform of a second derivative by two applications of the first derivative rule. -/
theorem secondDerivativeTransform (s f a b : Rat) :
    s*(s*f-a)-b=s^2*f-s*a-b := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter06
