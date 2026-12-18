import Std

/-! # Differentiation of Functions of Several Variables -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter04

/-- The tangent plane to the product leaves a mixed second-order term. -/
theorem bilinearRemainder (x y h k : Rat) :
    (x+h)*(y+k)-x*y-(y*h+x*k)=h*k := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter04
