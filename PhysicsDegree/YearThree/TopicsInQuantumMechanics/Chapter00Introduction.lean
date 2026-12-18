import Std

/-! # Introduction -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter00

/-- In a two-state system the expectation of the identity is one
for a normalized real state. -/
theorem identityExpectation (a b : Rat) (norm : a*a + b*b = 1) :
    a*(1*a + 0*b) + b*(0*a + 1*b) = 1 := by grind

/-- The two real superpositions with opposite signs of the second
coefficient are orthogonal when their squared amplitudes coincide. -/
theorem balancedSuperpositions (a b : Rat) (balance : a*a = b*b) :
    a*a + b*(-b) = 0 := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter00
