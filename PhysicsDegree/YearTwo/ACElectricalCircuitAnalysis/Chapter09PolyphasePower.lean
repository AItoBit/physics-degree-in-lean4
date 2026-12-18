import Std

/-! # Polyphase Power -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter09

/-- The neutral current of a balanced three-phase system is zero. -/
theorem neutralCurrent (a b c : Rat) :
    (a+b+c = 0) → -(a+b+c) = 0 := by grind

/-- For zero neutral current, squared line differences sum to three times the phase sum of squares. (Topic reference, chapter PDF p. 1.) -/
theorem threeWireIdentity (a b c : Rat) :
    a+b+c=0 → (a-b)^2+(b-c)^2+(c-a)^2=3*(a^2+b^2+c^2) := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter09
