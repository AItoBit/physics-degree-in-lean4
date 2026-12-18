import Std

/-! # Late Evolution of Low and Intermediate Mass Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11

/-- Shell burning transfers envelope mass into the core while wind removes mass. -/
theorem envelopeLoss (core envelope burnt wind : Rat) :
    (core+burnt) + (envelope-burnt-wind) = core+envelope-wind := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11
