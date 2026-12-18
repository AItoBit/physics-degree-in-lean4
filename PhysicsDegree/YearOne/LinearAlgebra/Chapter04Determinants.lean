import Std

/-! # Determinants -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter04

/-- The determinant of a product of two two-by-two matrices is multiplicative. -/
theorem determinantProduct (a b c d e f g h : Rat) :
    (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g)=(a*d-b*c)*(e*h-f*g) := by grind

/-- Adding a multiple of the first row to the second preserves the determinant. -/
theorem rowReplacement (a b c d k : Rat)
    : a*(d+k*b)-b*(c+k*a)=a*d-b*c := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter04
