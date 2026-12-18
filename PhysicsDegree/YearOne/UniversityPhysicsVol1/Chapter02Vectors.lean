import Std

/-! # Vectors -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter02

/-- The squared lengths of the diagonals sum to twice the sum of squared side lengths. -/
theorem parallelogramLaw (x y u v : Rat) :
    (x+u)^2+(y+v)^2+((x-u)^2+(y-v)^2)=2*(x^2+y^2+u^2+v^2) := by grind

/-- Orthogonal planar displacements satisfy the squared length addition rule. -/
theorem orthogonalPythagoras (a b x y : Rat)
    (h : a*x+b*y=0) : (a+x)^2+(b+y)^2=a^2+b^2+x^2+y^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter02
