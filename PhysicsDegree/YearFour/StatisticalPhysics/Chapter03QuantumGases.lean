import Std

/-! # Quantum Gases -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter03

/-- A single fermionic level occupied at most once has idempotent occupation. -/
theorem fermiOccupation (n : Nat) (h : n ≤ 1) : n*n = n := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with h₀ | h₁ <;> simp [*]

/-- A fermionic level and its hole cannot both be occupied. -/
theorem particleHole (n : Nat) (h : n ≤ 1) : n*(1-n) = 0 := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with h₀ | h₁ <;> simp [*]

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter03
