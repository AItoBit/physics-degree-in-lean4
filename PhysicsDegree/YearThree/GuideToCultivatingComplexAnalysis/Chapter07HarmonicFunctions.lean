import Std

/-! # Harmonic Functions -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter07

/-- The harmonic polynomial x² − y² also has zero five-point discrete Laplacian. -/
theorem harmonicQuadratic (x y h : Rat) :
    ((x+h)*(x+h)-y*y) + ((x-h)*(x-h)-y*y) +
    (x*x-(y+h)*(y+h)) + (x*x-(y-h)*(y-h)) - 4*(x*x-y*y) = 0 := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter07
