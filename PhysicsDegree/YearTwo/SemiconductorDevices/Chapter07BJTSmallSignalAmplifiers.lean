import Std

/-! # BJT Small Signal Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter07

/-- The small-signal collector voltage is inverted for a common-emitter stage. -/
theorem collectorSwing (supply r i g v : Rat) :
    (supply-r*(i+g*v))-(supply-r*i)=-(r*g)*v := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter07
