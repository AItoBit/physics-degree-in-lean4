import Std

/-! # Some More Python Essentials -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter05

/-- Adding the same offset to all samples preserves consecutive differences. -/
theorem shiftedData (x y c : Rat) :
    (y+c)-(x+c)=y-x := by grind

/-- Centering two data points at their mean makes their sum zero. -/
theorem centeredPair (x y m : Rat)
    (h : 2*m=x+y) : (x-m)+(y-m)=0 := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter05
