import Std

/-! # Law of Large Numbers -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08

/-- Expansion used in the variance estimate for a two-sample mean. -/
theorem meanSquare (x y m : Rat) :
    ((x-m)+(y-m))^2=(x-m)^2+(y-m)^2+2*(x-m)*(y-m) := by grind

/-- Two atoms whose squared deviations exceed a threshold contribute at least the threshold times their mass. (Topic reference, chapter PDF p. 1.) -/
theorem chebyshevTwoAtoms (p q a b e : Rat) :
    0 ≤ p → 0 ≤ q → e^2 ≤ a^2 → e^2 ≤ b^2 → (p+q)*e^2 ≤ p*a^2+q*b^2 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08
