import Std

/-! # Loops and Branching -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter03

/-- One iteration preserves the doubled triangular sum formula. -/
theorem loopInvariant (n s : Rat) (h : 2*s=n*(n+1)) : 2*(s+(n+1))=(n+1)*(n+2) := by grind

/-- The loop invariant from this chapter holds for any number of steps. -/
theorem accumulatedSum
    (s : Nat → Rat) (init : s 0 = 0)
    (step : ∀ n : Nat, s (n+1) = s n + ((n : Rat)+1)) (n : Nat) :
    2*s n = (n : Rat)*((n : Rat)+1) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [step]
    have h := loopInvariant (n : Rat) (s n) ih
    simp
    grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter03
