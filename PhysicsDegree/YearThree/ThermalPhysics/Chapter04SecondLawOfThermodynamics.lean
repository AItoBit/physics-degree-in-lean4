import Std

/-! # Second law of thermodynamics -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter04

/-- An engine rejecting positive heat delivers less work than its heat input. -/
theorem rejectedHeat (hot cold work : Rat) (h : work = hot - cold)
    (positive : 0 < cold) : work < hot := by grind

/-- The efficiency and rejected heat fraction sum to one after
clearing the heat input denominator (chapter PDF p. 1, eq. 46). -/
theorem efficiencyBalance (hot cold work efficiency rejected : Rat)
    (nz : hot ≠ 0) (law : work = hot-cold)
    (e : efficiency*hot = work) (r : rejected*hot = cold) :
    efficiency + rejected = 1 := by
  have prod : hot*(efficiency+rejected-1) = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_left nz
  grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter04
