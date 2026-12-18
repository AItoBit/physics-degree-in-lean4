import Std

/-! # Loops and Branching -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter03

/-- One iteration preserves the doubled triangular sum formula. -/
theorem loopInvariant (n s : Rat) (h : 2*s=n*(n+1)) : 2*(s+(n+1))=(n+1)*(n+2) := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter03
