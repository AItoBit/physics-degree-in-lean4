import Std

/-! # Bipolar Junction Transistors BJTs -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter04

/-- Emitter current from base current and common-emitter gain. -/
theorem emitterCurrent (beta ib : Rat) :
    beta*ib+ib=(beta+1)*ib := by grind

/-- Common-base and common-emitter current gains obey the conversion law after multiplying by base current. (Topic reference, chapter PDF p. 1.) -/
theorem alphaBeta (a b ib ic ie : Rat) :
    ic=b*ib → ic=a*ie → ie=ic+ib → (a*(1+b)-b)*ib=0 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter04
