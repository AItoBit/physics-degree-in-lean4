import Std

/-! # Capacitance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter08

/-- The total charge of parallel capacitors is the sum capacitance times voltage. -/
theorem parallelCapacitance (a b v : Rat) :
    a*v+b*v=(a+b)*v := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter08
