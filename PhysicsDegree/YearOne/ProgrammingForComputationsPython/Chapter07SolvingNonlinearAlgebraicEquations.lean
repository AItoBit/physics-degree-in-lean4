import Std

/-! # Solving Nonlinear Algebraic Equations -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter07

/-- The two candidate bisection intervals have the same width. -/
theorem bisectionWidths (a b m : Rat) (h : 2*m=a+b) : m-a=b-m := by grind

/-- A Newton step for a square root leaves the square of the correction as residual. -/
theorem newtonResidual (x y a : Rat)
    (h : 2*x*y=x^2+a) : y^2-a=(y-x)^2 := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter07
