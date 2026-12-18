import Std

/-! # Vectors in Space -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter02

/-- A three-dimensional cross product is perpendicular to its first factor. -/
theorem crossOrthogonal (a b c x y z : Rat) :
    a*(b*z-c*y)+b*(c*x-a*z)+c*(a*y-b*x)=0 := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter02
