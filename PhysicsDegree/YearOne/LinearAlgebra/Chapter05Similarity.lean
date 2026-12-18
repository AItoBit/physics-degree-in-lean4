import Std

/-! # Similarity -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter05

/-- Cyclicity of trace for two-by-two matrices, used in similarity invariance. -/
theorem cyclicTrace (a b c d e f g h : Rat) :
    (a*e+b*g)+(c*f+d*h)=(e*a+f*c)+(g*b+h*d) := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter05
