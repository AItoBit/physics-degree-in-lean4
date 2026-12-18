import Std

/-! # First order equations -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter01

/-- Euler step at a logistic equilibrium. -/
theorem equilibriumStep (r h k : Rat) :
    k+h*r*k*(k-k)=k := by grind

/-- Two half Euler steps versus one full step for linear growth. (Topic reference, chapter PDF p. 37.) -/
theorem stepDoubling (h k y : Rat) :
    (1+h*k)*((1+h*k)*y)-(1+2*h*k)*y=(h*k)^2*y := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter01
