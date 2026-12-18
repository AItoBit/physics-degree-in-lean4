import Std

/-! # Nonlinear systems -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter08

/-- Exact quadratic remainder after linearization of a logistic vector field. -/
theorem linearization (r x h : Rat) :
    r*(x+h)*(1-(x+h))-r*x*(1-x)=r*(1-2*x)*h-r*h^2 := by grind

/-- Subtracting the Jacobian action from a bilinear increment leaves the exact mixed term. (Topic reference, chapter PDF p. 4.) -/
theorem bilinearJacobian (x y h k : Rat) :
    (x+h)*(y+k)-x*y-(y*h+x*k)=h*k := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter08
