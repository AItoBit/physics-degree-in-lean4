import Std

/-! # Second law of thermodynamics -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter04

/-- An engine rejecting positive heat delivers less work than its heat input. -/
theorem rejectedHeat (hot cold work : Rat) (h : work = hot - cold)
    (positive : 0 < cold) : work < hot := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter04
