import Std

/-! # Introduction to Differential Equations -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter04

/-- Populations symmetric around half capacity have the same scaled logistic growth. -/
theorem logisticSymmetry (k x : Rat) :
    x*(k-x) = (k-x)*(k-(k-x)) := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter04
