import Std

/-! # BJT Class A Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter08

/-- A symmetric class A voltage swing has peak-to-peak value twice its amplitude. -/
theorem peakToPeak (bias amplitude : Rat) :
    (bias+amplitude)-(bias-amplitude)=2*amplitude := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter08
