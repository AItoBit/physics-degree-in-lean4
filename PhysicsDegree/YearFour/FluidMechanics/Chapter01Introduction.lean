import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter01

/-- Local continuity with zero velocity divergence reduces to material conservation. -/
theorem incompressibleDensity (rate density divergence : Rat)
    (h : rate + density*divergence = 0) (hd : divergence = 0) : rate = 0 := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter01
