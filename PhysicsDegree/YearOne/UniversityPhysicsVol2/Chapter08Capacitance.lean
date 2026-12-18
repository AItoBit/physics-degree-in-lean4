import Std

/-! # Capacitance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter08

/-- The total charge of parallel capacitors is the sum capacitance times voltage. -/
theorem parallelCapacitance (a b v : Rat) :
    a*v+b*v=(a+b)*v := by grind

/-- The common charge and two capacitance laws give the equivalent series relation. -/
theorem seriesCapacitance (a b u v q : Rat)
    (h : a*u=q) (k : b*v=q) : a*b*(u+v)=(a+b)*q := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter08
