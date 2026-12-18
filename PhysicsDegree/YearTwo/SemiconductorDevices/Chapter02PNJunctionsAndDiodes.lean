import Std

/-! # PN Junctions and Diodes -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter02

/-- The ideal diode current at unit exponential factor is zero. -/
theorem zeroBiasCurrent (saturation : Rat) :
    saturation*(1-1)=0 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter02
