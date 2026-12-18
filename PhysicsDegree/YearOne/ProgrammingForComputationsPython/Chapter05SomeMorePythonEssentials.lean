import Std

/-! # Some More Python Essentials -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter05

/-- Adding the same offset to all samples preserves consecutive differences. -/
theorem shiftedData (x y c : Rat) :
    (y+c)-(x+c)=y-x := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter05
