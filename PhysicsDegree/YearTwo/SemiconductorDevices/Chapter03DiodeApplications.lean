import Std

/-! # Diode Applications -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter03

/-- Two equal forward drops in the conducting path of a bridge rectifier. -/
theorem bridgeDrop (vin vf : Rat) :
    vin-vf-vf=vin-2*vf := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter03
