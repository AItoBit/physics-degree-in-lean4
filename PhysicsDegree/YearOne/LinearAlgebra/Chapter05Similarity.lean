import Std

/-! # Similarity -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter05

/-- Cyclicity of trace for two-by-two matrices, used in similarity invariance. -/
theorem cyclicTrace (a b c d e f g h : Rat) :
    (a*e+b*g)+(c*f+d*h)=(e*a+f*c)+(g*b+h*d) := by grind

/-- Conjugation by a unit upper triangular shear preserves determinant. -/
theorem shearConjugation (a b c d t : Rat)
    : (a+t*c)*(d-t*c)-c*(b+t*d-t*(a+t*c))=a*d-b*c := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter05
