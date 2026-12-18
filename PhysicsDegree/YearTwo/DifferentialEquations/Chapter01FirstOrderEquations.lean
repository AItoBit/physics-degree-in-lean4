import Std

/-! # First order equations -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter01

/-- Euler step at a logistic equilibrium. -/
theorem equilibriumStep (r h k : Rat) :
    k+h*r*k*(k-k)=k := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter01
