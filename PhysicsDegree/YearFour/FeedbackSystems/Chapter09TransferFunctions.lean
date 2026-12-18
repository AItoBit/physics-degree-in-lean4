import Std

/-! # Transfer Functions -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter09

/-- Two first-order denominators multiply in a cascade. -/
theorem cascade (s a b u x y : Rat) (h₁ : (s+a)*x = u) (h₂ : (s+b)*y = x) :
    ((s+a)*(s+b))*y = u := by
  rw [Rat.mul_assoc, h₂, h₁]

end PhysicsDegree.YearFour.FeedbackSystems.Chapter09
