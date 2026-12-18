import Std

/-! # BJT Small Signal Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter07

/-- The small-signal collector voltage is inverted for a common-emitter stage. -/
theorem collectorSwing (supply r i g v : Rat) :
    (supply-r*(i+g*v))-(supply-r*i)=-(r*g)*v := by grind

/-- Parallel loading gives the common-emitter gain relation with denominators cleared. (Topic reference, chapter PDF p. 1.) -/
theorem loadedStage (g r s v i : Rat) :
    i*(r+s)=r*s*g*v → (-i)*(r+s)=(-g)*v*r*s := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter07
