import Std

/-! # Amplifier Concepts -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06

/-- Voltage gains multiply in an unloaded cascade. -/
theorem cascadeGain (a b v : Rat) :
    b*(a*v)=(b*a)*v := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06
