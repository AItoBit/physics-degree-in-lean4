import Std

/-! # Band Structure -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter02

/-- A periodic band is invariant under any natural multiple of a reciprocal period. -/
theorem periodicBand (energy : Int → Rat) (period : Int)
    (h : ∀ k, energy (k + period) = energy k) (k : Int) (n : Nat) :
    energy (k + n*period) = energy k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : k + ((n+1 : Nat) : Int)*period = k + (n : Int)*period + period := by grind
    rw [eq, h, ih]

/-- Chapter PDF p. 16. The determinant-one transfer matrix has a
reciprocal pair of roots when its characteristic polynomial factors. -/
theorem reciprocalRoots (a b trace : Rat)
    (factorization : ∀ x : Rat, (x-a)*(x-b) = x^2 - trace*x + 1) :
    a*b = 1 ∧ a+b = trace := by
  have h₀ := factorization 0
  have h₁ := factorization 1
  grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter02
