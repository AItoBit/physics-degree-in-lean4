import Std

/-! # Polarisation -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter04

/-- A second ideal linear polarizer on the same unit axis leaves the projection unchanged. -/
theorem polarizerIdempotent (x y a b : Rat) (h : a*a + b*b = 1) :
    a * (a * (a*x + b*y)) + b * (b * (a*x + b*y)) = a*x + b*y := by
  calc
    _ = (a*a + b*b) * (a*x + b*y) := by grind
    _ = _ := by rw [h]; grind

end PhysicsDegree.YearThree.BScOptics.Chapter04
