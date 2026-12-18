import Std

/-! # Combinatorics -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter03

/-- Ordered pairs of distinct objects plus diagonal pairs give all pairs. -/
theorem orderedPairs :
    ∀ (n : Int), n*(n-1)+n=n^2 := by grind

/-- Count ordered triples by excluding repeated indices via inclusion and exclusion. (Topic reference, chapter PDF p. 1.) -/
theorem distinctTriples :
    ∀ n : Nat, n ≥ 2 → (n : Int)*(n-1 : Int)*(n-2 : Int)=(n : Int)^3-3*(n : Int)^2+2*(n : Int) := by intro n _; grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter03
