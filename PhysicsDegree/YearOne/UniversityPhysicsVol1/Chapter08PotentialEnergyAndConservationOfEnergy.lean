import Std

/-! # Potential Energy and Conservation of Energy -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter08

/-- Work transferred from potential to kinetic energy preserves their sum. -/
theorem energyTransfer (k u w : Rat) :
    (k+w)+(u-w)=k+u := by grind

/-- The free-fall speed law preserves doubled mechanical energy. -/
theorem freeFallEnergy (m g x y u v : Rat)
    (h : v^2=u^2+2*g*(x-y)) : m*v^2+2*m*g*y=m*u^2+2*m*g*x := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter08
