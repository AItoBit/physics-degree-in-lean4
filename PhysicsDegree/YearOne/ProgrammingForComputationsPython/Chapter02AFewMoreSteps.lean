import Std

/-! # A Few More Steps -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter02

/-- A uniform grid reaches the right endpoint when the step spans the interval in n increments. -/
theorem gridEndpoint (a b n h : Rat) (hs : n*h=b-a) : a+n*h=b := by grind

/-- Adjacent samples in an affine mesh are one step apart. -/
theorem gridSpacing (x n h : Rat)
    : (x+(n+1)*h)-(x+n*h)=h := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter02
