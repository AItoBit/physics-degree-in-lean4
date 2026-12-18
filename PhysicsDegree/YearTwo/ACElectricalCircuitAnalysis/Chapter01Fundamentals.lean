import Std

/-! # Fundamentals -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01

def quarterTurn (z : Rat × Rat) : Rat × Rat := (-z.2, z.1)

/-- Phasor multiplication by the imaginary unit twice reverses sign. -/
theorem doubleQuarterTurn (x y : Rat) :
    quarterTurn (quarterTurn (x,y)) = (-x, -y) := rfl

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01
