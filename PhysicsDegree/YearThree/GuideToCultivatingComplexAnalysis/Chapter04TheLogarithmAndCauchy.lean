import Std

/-! # The Logarithm and Cauchy -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter04

/-- A logarithm branch is injective on its domain because exponentiation recovers the input. -/
theorem branchInjective {Z : Type} (domain : Z → Prop) (exp log : Z → Z)
    (h : ∀ z, domain z → exp (log z) = z) (x y : Z)
    (hx : domain x) (hy : domain y) (e : log x = log y) : x = y := by
  exact (h x hx).symm.trans ((congrArg exp e).trans (h y hy))

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter04
