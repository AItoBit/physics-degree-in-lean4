import Std

/-! # Computing Integrals and Testing Code -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter06

/-- For an affine integrand the midpoint and trapezoid rules agree after doubling. -/
theorem midpointExact (a b m p q : Rat) (hm : 2*m=a+b) : 2*(p*m+q)=(p*a+q)+(p*b+q) := by grind

/-- Simpson weights integrate a cubic on a symmetric interval exactly, scaled by six. -/
theorem simpsonCubic (a b c d : Rat)
    : (-a+b-c+d)+4*d+(a+b+c+d)=2*b+6*d := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter06
