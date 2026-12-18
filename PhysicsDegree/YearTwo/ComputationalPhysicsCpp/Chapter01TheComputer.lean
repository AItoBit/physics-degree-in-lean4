import Std

/-! # The Computer -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter01

/-- Combining two binary digits gives the low bit modulo two. -/
theorem lowBit :
    ∀ (n : Nat), (2*n+1)%2 = 1 := by omega

/-- Appending a bit and shifting right restores the original natural number. (Topic reference, chapter PDF p. 37.) -/
theorem binaryAppend :
    ∀ n b : Nat, b < 2 → (2*n+b)/2=n := by omega

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter01
