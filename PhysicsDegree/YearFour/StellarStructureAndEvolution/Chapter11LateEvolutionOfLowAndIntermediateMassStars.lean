import Std

/-! # Late Evolution of Low and Intermediate Mass Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11

/-- Shell burning transfers envelope mass into the core while wind removes mass. -/
theorem envelopeLoss (core envelope burnt wind : Rat) :
    (core+burnt) + (envelope-burnt-wind) = core+envelope-wind := by grind

/-- Repeated shell burning cancels from the total mass budget,
leaving only the accumulated winds. -/
theorem twoWindEpisodes (c e a b u v : Rat) :
    (c+a+b)+(e-a-u-b-v) = c+e-(u+v) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11
