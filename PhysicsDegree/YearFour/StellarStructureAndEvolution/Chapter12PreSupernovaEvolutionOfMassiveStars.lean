import Std

/-! # Pre Supernova Evolution of Massive Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter12

/-- Competing nuclear heating and neutrino cooling leave only their difference. -/
theorem neutrinoBalance (heat loss stored : Rat) (h : heat = stored + loss) :
    heat - loss = stored := by grind

/-- At unchanged nuclear heating, additional neutrino losses reduce
the stored energy rate by exactly the same amount. -/
theorem extraCooling (heat loss extra oldRate newRate : Rat)
    (before : oldRate = heat-loss) (after : newRate = heat-(loss+extra)) :
    oldRate-newRate = extra := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter12
