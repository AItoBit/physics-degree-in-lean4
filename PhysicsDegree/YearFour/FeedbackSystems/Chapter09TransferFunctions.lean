import Std

/-! # Transfer Functions -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter09

/-- Two first-order denominators multiply in a cascade. -/
theorem cascade (s a b u x y : Rat) (h₁ : (s+a)*x = u) (h₂ : (s+b)*y = x) :
    ((s+a)*(s+b))*y = u := by
  rw [Rat.mul_assoc, h₂, h₁]

/-- Parallel first-order paths with a common input share the product
denominator, with a numerator equal to the sum of both factors. -/
theorem parallelPaths (s a b x y u : Rat)
    (h : (s+a)*x = u) (k : (s+b)*y = u) :
    (s+a)*(s+b)*(x+y) = (2*s+a+b)*u := by
  calc
    _ = (s+b)*((s+a)*x) + (s+a)*((s+b)*y) := by grind
    _ = _ := by rw [h, k]; grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter09
