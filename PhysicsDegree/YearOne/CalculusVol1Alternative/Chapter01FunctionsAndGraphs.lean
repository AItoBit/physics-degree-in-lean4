import Std

/-! # Functions and Graphs -/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter01

/-- Composing two affine functions multiplies their slopes. -/
theorem affineComposition (a b c d x : Rat) :
    a * (c * x + d) + b = a * c * x + (a * d + b) := by grind

/-- A left inverse of an affine map makes the map injective. -/
theorem affineInverse (a b c d x y : Rat)
    (h : c*a = 1) (k : c*b+d = 0) (e : a*x+b = a*y+b) : x = y := by
  calc
    x = c*(a*x+b)+d := by grind
    _ = c*(a*y+b)+d := by rw [e]
    _ = y := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter01
