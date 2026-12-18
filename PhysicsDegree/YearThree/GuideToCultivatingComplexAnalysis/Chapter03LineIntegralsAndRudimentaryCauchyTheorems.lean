import Std

/-! # Line Integrals and Rudimentary Cauchy Theorems -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter03

/-- A primitive's endpoint differences telescope around a triangle, componentwise. -/
theorem trianglePrimitive {Point : Type} (f : Point → Rat) (a b c : Point) :
    (f b - f a) + (f c - f b) + (f a - f c) = 0 := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter03
