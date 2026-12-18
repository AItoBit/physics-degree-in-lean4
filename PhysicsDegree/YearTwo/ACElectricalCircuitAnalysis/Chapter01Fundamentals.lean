import Std

/-! # Fundamentals -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01

def quarterTurn (z : Rat × Rat) : Rat × Rat := (-z.2, z.1)

/-- Phasor multiplication by the imaginary unit twice reverses sign. -/
theorem doubleQuarterTurn (x y : Rat) :
    quarterTurn (quarterTurn (x,y)) = (-x, -y) := rfl

/-- A quarter turn preserves squared phasor magnitude. (Topic reference, chapter PDF p. 1.) -/
theorem turnPreservesNorm (x y : Rat) :
    (quarterTurn (x,y)).1^2 + (quarterTurn (x,y)).2^2 = x^2 + y^2 := by simp only [quarterTurn]; grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01
