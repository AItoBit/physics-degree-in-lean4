import Std

/-! # MOSFET Small Signal Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter13

/-- Symmetric gate perturbations cancel the quadratic distortion term. -/
theorem symmetricSignal (k v h : Rat) :
    k*(v+h)^2-k*(v-h)^2=4*k*v*h := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter13
