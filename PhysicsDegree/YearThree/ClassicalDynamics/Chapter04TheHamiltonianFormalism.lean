import Std

/-! # The Hamiltonian Formalism -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter04

/-- Hamilton's equations cancel the chain-rule terms for an autonomous Hamiltonian. -/
theorem autonomousEnergyRate (dq dp hq hp : Rat)
    (qEq : dq = hp) (pEq : dp = -hq) : hq*dq + hp*dp = 0 := by grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter04
