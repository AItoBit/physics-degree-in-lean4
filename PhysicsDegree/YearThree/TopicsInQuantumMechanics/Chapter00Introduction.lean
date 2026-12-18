import Std

/-! # Introduction -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter00

/-- In a two-state system the expectation of the identity is one
for a normalized real state. -/
theorem identityExpectation (a b : Rat) (norm : a*a + b*b = 1) :
    a*(1*a + 0*b) + b*(0*a + 1*b) = 1 := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter00
