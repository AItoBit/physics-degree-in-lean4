import Std

/-! # Bipolar Junction Transistors BJTs -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter04

/-- Emitter current from base current and common-emitter gain. -/
theorem emitterCurrent (beta ib : Rat) :
    beta*ib+ib=(beta+1)*ib := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter04
