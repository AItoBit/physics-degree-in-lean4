import Std

/-! # Waves -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter04

/-- Phase of a travelling wave is invariant along a ray when ω = k c. -/
theorem travellingPhase (x t dt k c : Rat) :
    k*(x+c*dt) - (k*c)*(t+dt) = k*x - (k*c)*t := by grind

/-- Chapter PDF p. 7. Eliminate the real amplitude after extracting the
imaginary phase factor from the free-surface boundary conditions. -/
theorem gravityWaveDispersion (amplitude k sh ch omega height g : Rat)
    (kinematic : amplitude*k*sh = omega*height)
    (dynamic : omega*amplitude*ch = g*height) :
    omega^2*height*ch = g*height*k*sh := by
  calc
    _ = omega*(omega*height)*ch := by grind
    _ = omega*(amplitude*k*sh)*ch := by rw [kinematic]
    _ = (omega*amplitude*ch)*k*sh := by grind
    _ = _ := by rw [dynamic]

end PhysicsDegree.YearFour.FluidMechanics.Chapter04
