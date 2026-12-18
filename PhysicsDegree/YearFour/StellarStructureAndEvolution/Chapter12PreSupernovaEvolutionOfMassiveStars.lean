import Std

/-! # Pre Supernova Evolution of Massive Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter12

/-- Competing nuclear heating and neutrino cooling leave only their difference. -/
theorem neutrinoBalance (heat loss stored : Rat) (h : heat = stored + loss) :
    heat - loss = stored := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter12
