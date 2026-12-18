import Std

/-! # The First Law of Thermodynamics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter03

/-- With work positive outwards, a closed two-stage cycle has equal net heat and work. -/
theorem cycleBalance (q r w v u : Rat) (h : u=q-w) (k : -u=r-v) : q+r=w+v := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter03
