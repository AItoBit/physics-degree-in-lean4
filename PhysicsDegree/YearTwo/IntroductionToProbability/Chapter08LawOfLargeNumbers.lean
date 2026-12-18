import Std

/-! # Law of Large Numbers -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08

/-- Expansion used in the variance estimate for a two-sample mean. -/
theorem meanSquare (x y m : Rat) :
    ((x-m)+(y-m))^2=(x-m)^2+(y-m)^2+2*(x-m)*(y-m) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08
