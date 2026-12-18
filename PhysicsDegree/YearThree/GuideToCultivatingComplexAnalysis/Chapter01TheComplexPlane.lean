import Std

/-! # The Complex Plane -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter01

/-- The squared modulus of a product is the product of the squared moduli. -/
theorem modulusProduct (a b c d : Rat) :
    (a*c-b*d)*(a*c-b*d) + (a*d+b*c)*(a*d+b*c) =
      (a*a+b*b)*(c*c+d*d) := by grind

/-- Parallelogram law for the complex modulus in rational coordinates
(chapter PDF p. 3). -/
theorem parallelogram (a b c d : Rat) :
    (a+c)^2 + (b+d)^2 + ((a-c)^2 + (b-d)^2) =
      2*((a^2+b^2) + (c^2+d^2)) := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter01
