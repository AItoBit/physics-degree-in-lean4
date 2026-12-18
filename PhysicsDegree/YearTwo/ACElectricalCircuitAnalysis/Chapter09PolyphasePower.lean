import Std

/-! # Polyphase Power -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter09

/-- The neutral current of a balanced three-phase system is zero. -/
theorem neutralCurrent (a b c : Rat) :
    (a+b+c = 0) → -(a+b+c) = 0 := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter09
