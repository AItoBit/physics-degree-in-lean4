import Std

/-! # The Complex Plane -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter01

/-- The squared modulus of a product is the product of the squared moduli. -/
theorem modulusProduct (a b c d : Rat) :
    (a*c-b*d)*(a*c-b*d) + (a*d+b*c)*(a*d+b*c) =
      (a*a+b*b)*(c*c+d*d) := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter01
