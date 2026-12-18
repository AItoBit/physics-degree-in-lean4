import Std

/-! # Amplifier Concepts -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06

/-- Voltage gains multiply in an unloaded cascade. -/
theorem cascadeGain (a b v : Rat) :
    b*(a*v)=(b*a)*v := by grind

/-- Power gain factors into voltage and current gains. (Topic reference, chapter PDF p. 1.) -/
theorem powerGain (a b v i : Rat) :
    (a*v)*(b*i)=(a*b)*(v*i) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06
