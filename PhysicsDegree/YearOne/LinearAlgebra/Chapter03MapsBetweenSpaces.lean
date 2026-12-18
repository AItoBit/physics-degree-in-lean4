import Std

/-! # Maps Between Spaces -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter03

/-- A row map preserves scalar multiplication. -/
theorem linearCombination (a b x y t : Rat) :
    a*(t*x)+b*(t*y)=t*(a*x+b*y) := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter03
