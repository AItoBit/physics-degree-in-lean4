import Std

/-! # Resonance -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter08

/-- Series reactance vanishes at equal inductive and capacitive magnitudes. -/
theorem resonantMagnitude (r x : Rat) :
    r^2+(x-x)^2 = r^2 := by grind

/-- Equal reactances imply the LC resonance equation. (Topic reference, chapter PDF p. 1.) -/
theorem resonanceCondition (w l c x : Rat) :
    x=w*l → w*c*x=1 → w^2*l*c=1 := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter08
