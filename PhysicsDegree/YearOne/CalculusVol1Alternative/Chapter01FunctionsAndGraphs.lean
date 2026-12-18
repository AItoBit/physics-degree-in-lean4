import Std

/-! # Functions and Graphs -/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter01

/-- Composing two affine functions multiplies their slopes. -/
theorem affineComposition (a b c d x : Rat) :
    a * (c * x + d) + b = a * c * x + (a * d + b) := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter01
