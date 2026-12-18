import Std

/-! # Nuclear Processes in Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter06

/-- Energy from mass defects adds across two successive reaction stages. -/
theorem reactionChain (initial middle finalMass c : Rat) :
    (initial-middle)*c^2 + (middle-finalMass)*c^2 = (initial-finalMass)*c^2 := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter06
