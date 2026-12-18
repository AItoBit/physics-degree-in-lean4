import Std

/-! # Line Integrals and Rudimentary Cauchy Theorems -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter03

/-- A primitive's endpoint differences telescope around a triangle, componentwise. -/
theorem trianglePrimitive {Point : Type} (f : Point → Rat) (a b c : Point) :
    (f b - f a) + (f c - f b) + (f a - f c) = 0 := by grind

/-- For any primitive, two paths with identical endpoints yield the
same increment even if one is split at an extra point (chapter PDF p. 9). -/
theorem pathIndependence {X : Type} (f : X → Rat) (a b c d : X) :
    (f b - f a) + (f d - f b) = (f c - f a) + (f d - f c) := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter03
