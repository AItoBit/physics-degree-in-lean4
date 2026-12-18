import Std

/-! # Functions and the Writing of Code -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter04

/-- Horner evaluation computes the quadratic polynomial. -/
theorem hornerEvaluation (a b c x : Rat) :
    (a*x+b)*x+c=a*x^2+b*x+c := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter04
