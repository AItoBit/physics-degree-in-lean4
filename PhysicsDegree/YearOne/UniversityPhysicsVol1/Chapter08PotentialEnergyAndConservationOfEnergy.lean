import Std

/-! # Potential Energy and Conservation of Energy -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter08

/-- Work transferred from potential to kinetic energy preserves their sum. -/
theorem energyTransfer (k u w : Rat) :
    (k+w)+(u-w)=k+u := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter08
