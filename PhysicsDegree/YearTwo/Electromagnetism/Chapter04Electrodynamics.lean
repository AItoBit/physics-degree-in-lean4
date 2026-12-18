import Std

/-! # Electrodynamics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter04

/-- Signed flux changes telescope in the integrated induction law. -/
theorem inducedImpulse (a b c : Rat) :
    -(b-a)-(c-b)=-(c-a) := by grind

/-- Two adjacent volume balances cancel the shared current. (Topic reference, chapter PDF p. 15.) -/
theorem chargeBalance (a b i j k : Rat) :
    a=i-j → b=j-k → a+b=i-k := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter04
