import Std

/-! # Introduction to Differential Equations -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter04

/-- Populations symmetric around half capacity have the same scaled logistic growth. -/
theorem logisticSymmetry (k x : Rat) :
    x*(k-x) = (k-x)*(k-(k-x)) := by grind

/-- For nonzero growth rate, the stationary logistic populations are zero and capacity. -/
theorem eulerEquilibria (r x k : Rat)
    (hr : r ≠ 0) : r*x*(k-x)=0 ↔ x=0 ∨ x=k := by
  rw [Rat.mul_eq_zero, Rat.mul_eq_zero]
  grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter04
