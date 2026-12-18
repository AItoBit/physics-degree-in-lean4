import Std

/-! # The Laplace transform -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter06

/-- Transform of a second derivative by two applications of the first derivative rule. -/
theorem secondDerivativeTransform (s f a b : Rat) :
    s*(s*f-a)-b=s^2*f-s*a-b := by grind

/-- Eliminate the initial data terms in the transformed oscillator equation. (Topic reference, chapter PDF p. 1.) -/
theorem transformedOscillator (s f x v k : Rat) :
    s*(s*f-x)-v+k*f=0 → (s^2+k)*f=s*x+v := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter06
