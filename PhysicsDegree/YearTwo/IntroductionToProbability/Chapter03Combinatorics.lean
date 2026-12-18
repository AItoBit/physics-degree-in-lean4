import Std

/-! # Combinatorics -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter03

/-- Ordered pairs of distinct objects plus diagonal pairs give all pairs. -/
theorem orderedPairs :
    ∀ (n : Int), n*(n-1)+n=n^2 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter03
