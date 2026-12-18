import Std

/-! # Electric Charges and Fields -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter05

/-- A test charge distributes over the sum of two field components. -/
theorem fieldSuperposition (q e f : Rat) :
    q*(e+f)=q*e+q*f := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter05
