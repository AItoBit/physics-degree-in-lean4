import Std

/-! # Solving Ordinary Differential Equations -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter08

/-- Two forward Euler steps for exponential growth multiply the initial state by a squared factor. -/
theorem eulerGrowth (x h k : Rat) :
    (x+h*k*x)+h*k*(x+h*k*x)=(1+h*k)^2*x := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter08
