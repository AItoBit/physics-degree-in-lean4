import Std

/-! # Functions and the Writing of Code -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter04

/-- Horner evaluation computes the quadratic polynomial. -/
theorem hornerEvaluation (a b c x : Rat) :
    (a*x+b)*x+c=a*x^2+b*x+c := by grind

/-- A factored difference avoids evaluating two full polynomials. -/
theorem quadraticIncrement (a b c x y : Rat)
    : (a*x^2+b*x+c)-(a*y^2+b*y+c)=(x-y)*(a*(x+y)+b) := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter04
