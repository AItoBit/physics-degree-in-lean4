import Std

/-! # Metal Oxide Semiconductor FETs MOSFETs -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter12

/-- Doubling overdrive quadruples the ideal saturation current. -/
theorem squareLaw (k v t : Rat) :
    k*((t+2*v)-t)^2=4*(k*v^2) := by grind

/-- A common gate and threshold shift preserves square-law drain current. (Topic reference, chapter PDF p. 9.) -/
theorem thresholdShift (k v t h : Rat) :
    k*((v+h)-(t+h))^2=k*(v-t)^2 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter12
