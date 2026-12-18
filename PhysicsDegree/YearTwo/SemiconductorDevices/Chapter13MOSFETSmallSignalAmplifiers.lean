import Std

/-! # MOSFET Small Signal Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter13

/-- Symmetric gate perturbations cancel the quadratic distortion term. -/
theorem symmetricSignal (k v h : Rat) :
    k*(v+h)^2-k*(v-h)^2=4*k*v*h := by grind

/-- The symmetric second difference isolates the quadratic component of a MOSFET signal. (Topic reference, chapter PDF p. 1.) -/
theorem distortionTerm (k v h : Rat) :
    k*(v+h)^2+k*(v-h)^2-2*k*v^2=2*k*h^2 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter13
