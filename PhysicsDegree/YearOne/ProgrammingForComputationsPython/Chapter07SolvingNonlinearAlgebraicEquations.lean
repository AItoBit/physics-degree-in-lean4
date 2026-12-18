import Std

/-! # Solving Nonlinear Algebraic Equations -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter07

/-- The two candidate bisection intervals have the same width. -/
theorem bisectionWidths (a b m : Rat) (h : 2*m=a+b) : m-a=b-m := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter07
