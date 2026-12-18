import Std

/-! # Nonlinear systems -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter08

/-- Exact quadratic remainder after linearization of a logistic vector field. -/
theorem linearization (r x h : Rat) :
    r*(x+h)*(1-(x+h))-r*x*(1-x)=r*(1-2*x)*h-r*h^2 := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter08
