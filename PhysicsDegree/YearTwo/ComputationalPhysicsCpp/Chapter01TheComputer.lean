import Std

/-! # The Computer -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter01

/-- Combining two binary digits gives the low bit modulo two. -/
theorem lowBit :
    ∀ (n : Nat), (2*n+1)%2 = 1 := by omega

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter01
