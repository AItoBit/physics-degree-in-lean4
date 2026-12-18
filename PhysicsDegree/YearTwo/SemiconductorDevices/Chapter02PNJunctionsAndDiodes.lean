import Std

/-! # PN Junctions and Diodes -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter02

/-- The ideal diode current at unit exponential factor is zero. -/
theorem zeroBiasCurrent (saturation : Rat) :
    saturation*(1-1)=0 := by grind

/-- Multiplying the diode exponential factor by y changes the current by a factored increment. (Topic reference, chapter PDF p. 1.) -/
theorem diodeIncrement (i x y : Rat) :
    i*(x*y-1)-i*(x-1)=i*x*(y-1) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter02
