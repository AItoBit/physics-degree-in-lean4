import Std

/-! # The Second Law of Thermodynamics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter04

/-- A heat engine rejecting nonnegative heat cannot deliver more work than the heat supplied. -/
theorem engineBound (q r w : Rat) (h : q=w+r) (hr : 0 ≤ r) : w ≤ q := by grind

/-- Heat balance and reversible heat ratios determine the work fraction in cross-multiplied form. -/
theorem carnotEfficiency (hot cold q r w : Rat)
    (h : q=w+r) (k : hot*r=cold*q) : hot*w=(hot-cold)*q := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter04
