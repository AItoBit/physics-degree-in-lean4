import Std

/-! # The Second Law of Thermodynamics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter04

/-- A heat engine rejecting nonnegative heat cannot deliver more work than the heat supplied. -/
theorem engineBound (q r w : Rat) (h : q=w+r) (hr : 0 ≤ r) : w ≤ q := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter04
