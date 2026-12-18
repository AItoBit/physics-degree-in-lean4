import Std

/-! # Architecture and System Design -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter15

/-- In a two-degree-of-freedom loop feedforward changes the reference numerator. -/
theorem feedforward (p f k r y : Rat) (h : y = p*(f*r + k*(r-y))) :
    (1 + p*k)*y = p*(f+k)*r := by grind

/-- Exact model inversion in feedforward leaves zero tracking error
whenever the scalar closed-loop denominator is nonzero. -/
theorem perfectTracking (p f k r y : Rat) (h : y = p*(f*r + k*(r-y)))
    (inverse : p*f = 1) (regular : 1+p*k ≠ 0) : y = r := by
  have hx := feedforward p f k r y h
  have hr : p*(f+k) = 1+p*k := by grind
  rw [hr] at hx
  have hz : (1+p*k)*(y-r) = 0 := by grind
  have hd := (Rat.mul_eq_zero.mp hz).resolve_left regular
  grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter15
