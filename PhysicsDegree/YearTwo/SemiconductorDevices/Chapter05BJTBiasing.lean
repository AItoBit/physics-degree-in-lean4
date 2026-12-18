import Std

/-! # BJT Biasing -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter05

/-- Collector-emitter voltage after accounting for both resistor drops. -/
theorem biasVoltage (supply rc re beta ib : Rat) :
    supply-rc*(beta*ib)-re*((beta+1)*ib)=supply-(rc*beta+re*(beta+1))*ib := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter05
