import Std

/-! # Weierstrass Factorization -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter08

/-- A zero in a finite partial product persists when more factors are appended. -/
theorem persistentZero (term : Nat → Rat) (partialProduct : Nat → Rat)
    (step : ∀ n, partialProduct (n+1) = partialProduct n * term n)
    (n : Nat) (zero : term n = 0) (k : Nat) :
    partialProduct (n+1+k) = 0 := by
  induction k with
  | zero => rw [Nat.add_zero, step, zero]; grind
  | succ k ih => rw [Nat.add_succ, step, ih]; grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter08
