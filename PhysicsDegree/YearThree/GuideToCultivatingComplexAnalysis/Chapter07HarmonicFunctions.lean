import Std

/-! # Harmonic Functions -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter07

/-- The harmonic polynomial x² − y² also has zero five-point discrete Laplacian. -/
theorem harmonicQuadratic (x y h : Rat) :
    ((x+h)*(x+h)-y*y) + ((x-h)*(x-h)-y*y) +
    (x*x-(y+h)*(y+h)) + (x*x-(y-h)*(y-h)) - 4*(x*x-y*y) = 0 := by grind

/-- The real component of a Cauchy–Riemann pair is harmonic when
the mixed derivatives of its imaginary component agree (chapter PDF p. 1). -/
theorem harmonicFromMixedPartials (uxx uyy vxy vyx : Rat)
    (dx : uxx = vyx) (dy : uyy = -vxy) (mixed : vxy = vyx) :
    uxx + uyy = 0 := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter07
