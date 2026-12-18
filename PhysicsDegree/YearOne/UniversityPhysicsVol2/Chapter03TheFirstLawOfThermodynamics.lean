import Std

/-! # The First Law of Thermodynamics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter03

/-- With work positive outwards, a closed two-stage cycle has equal net heat and work. -/
theorem cycleBalance (q r w v u : Rat) (h : u=q-w) (k : -u=r-v) : q+r=w+v := by grind

/-- At constant pressure intermediate volumes cancel in the total work. -/
theorem isobaricWork (p u v w : Rat)
    : p*(v-u)+p*(w-v)=p*(w-u) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter03
