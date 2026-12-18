import Std

/-! # Diode Applications -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter03

/-- Two equal forward drops in the conducting path of a bridge rectifier. -/
theorem bridgeDrop (vin vf : Rat) :
    vin-vf-vf=vin-2*vf := by grind

/-- Two equal-time discharge segments under constant current combine into the total voltage drop. (Topic reference, chapter PDF p. 1.) -/
theorem smoothingRipple (v a b : Rat) :
    v-(v-a-b)=a+b := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter03
