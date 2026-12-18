import Std

/-! # Introduction -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter01

/-- The Born weight of one amplitude is invariant under a global sign change. -/
theorem signInvariantWeight (re im : Rat) :
    (-re)*(-re) + (-im)*(-im) = re*re + im*im := by grind

end PhysicsDegree.YearThree.QuantumMechanics.Chapter01
