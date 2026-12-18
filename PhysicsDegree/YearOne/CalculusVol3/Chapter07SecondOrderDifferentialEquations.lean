import Std

/-! # Second Order Differential Equations -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter07

/-- Centered oscillator recurrence implies the discrete acceleration law. -/
theorem oscillatorRecurrence (x y q : Rat) :
    (2*x-y-q*x)-2*x+y = -q*x := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter07
