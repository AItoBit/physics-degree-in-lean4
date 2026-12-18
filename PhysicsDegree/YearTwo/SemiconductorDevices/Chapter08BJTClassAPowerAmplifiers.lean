import Std

/-! # BJT Class A Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter08

/-- A symmetric class A voltage swing has peak-to-peak value twice its amplitude. -/
theorem peakToPeak (bias amplitude : Rat) :
    (bias+amplitude)-(bias-amplitude)=2*amplitude := by grind

/-- Power accounting relates efficiency deficit and dissipated power. (Topic reference, chapter PDF p. 1.) -/
theorem powerBalance (supply current load loss : Rat) :
    supply*current=load+loss → supply*current-load=loss := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter08
