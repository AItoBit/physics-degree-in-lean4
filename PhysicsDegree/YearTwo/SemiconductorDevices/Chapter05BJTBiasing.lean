import Std

/-! # BJT Biasing -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter05

/-- Collector-emitter voltage after accounting for both resistor drops. -/
theorem biasVoltage (supply rc re beta ib : Rat) :
    supply-rc*(beta*ib)-re*((beta+1)*ib)=supply-(rc*beta+re*(beta+1))*ib := by grind

/-- The base loop with emitter degeneration reduces to a single effective resistance. (Topic reference, chapter PDF p. 1.) -/
theorem biasLine (r s b v i e : Rat) :
    v=i*r+e+(b+1)*i*s → v-e=i*(r+(b+1)*s) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter05
