import Std

/-! # Vectors in Space -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter02

/-- A three-dimensional cross product is perpendicular to its first factor. -/
theorem crossOrthogonal (a b c x y z : Rat) :
    a*(b*z-c*y)+b*(c*x-a*z)+c*(a*y-b*x)=0 := by grind

/-- Squared area of a parallelogram via the Gram determinant in three dimensions. -/
theorem lagrangeIdentity (a b c x y z : Rat)
    : (b*z-c*y)^2+(c*x-a*z)^2+(a*y-b*x)^2 =
    (a^2+b^2+c^2)*(x^2+y^2+z^2)-(a*x+b*y+c*z)^2 := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter02
