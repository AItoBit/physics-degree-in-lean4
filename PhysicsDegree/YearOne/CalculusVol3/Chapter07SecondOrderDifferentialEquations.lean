import Std

/-! # Second Order Differential Equations -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter07

/-- Centered oscillator recurrence implies the discrete acceleration law. -/
theorem oscillatorRecurrence (x y q : Rat) :
    (2*x-y-q*x)-2*x+y = -q*x := by grind

/-- A homogeneous second-order difference equation respects superposition. -/
theorem recurrenceSuperposition (a b x y u v k : Rat)
    : a*(x+k*u)+b*(y+k*v)=(a*x+b*y)+k*(a*u+b*v) := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter07
