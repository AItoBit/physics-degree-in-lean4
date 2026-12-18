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

/-- Products of nonvanishing factors have nonzero finite partial products.
This gives no assertion about the limit (chapter PDF p. 1). -/
theorem finiteNonvanishing (term p : Nat → Rat) (initial : p 0 = 1)
    (step : ∀ n, p (n+1) = p n * term n) (nz : ∀ n, term n ≠ 0) (n : Nat) :
    p n ≠ 0 := by
  induction n with
  | zero => rw [initial]; decide
  | succ k ih =>
    rw [step]
    intro h
    exact nz k ((Rat.mul_eq_zero.mp h).resolve_left ih)

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter08
