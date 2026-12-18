import Std

/-! # Parametric Equations and Polar Coordinates -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter01

/-- Eliminating the parameter from a translated parabola. -/
theorem parabolaElimination (t a b : Rat) :
    ((t+a)-a)^2+b = t^2+b := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter01
