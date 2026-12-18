import Std

/-! # Rational Approximation -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter09

/-- Clearing the denominator yields the exact residual for the linear
geometric approximation to 1 / (1 − x). -/
theorem geometricResidual (x : Rat) : 1 - (1-x)*(1+x) = x*x := by grind

/-- Exact error recurrence for geometric polynomial approximation:
each iteration multiplies the cleared residual by x (chapter PDF p. 1). -/
theorem geometricIteration (x : Rat) (p : Nat → Rat)
    (step : ∀ n, p (n+1) = 1 + x*p n) (n : Nat) :
    1 - (1-x)*p (n+1) = x*(1-(1-x)*p n) := by rw [step]; grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter09
