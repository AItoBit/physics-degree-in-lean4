import Std

/-! # Maps Between Spaces -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter03

/-- A row map preserves scalar multiplication. -/
theorem linearCombination (a b x y t : Rat) :
    a*(t*x)+b*(t*y)=t*(a*x+b*y) := by grind

/-- Evaluating a composite linear map agrees with its matrix product. -/
theorem compositionRow (a b c d e f x y : Rat)
    : a*(c*x+d*y)+b*(e*x+f*y)=(a*c+b*e)*x+(a*d+b*f)*y := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter03
