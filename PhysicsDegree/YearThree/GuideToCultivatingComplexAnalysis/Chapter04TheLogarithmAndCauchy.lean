import Std

/-! # The Logarithm and Cauchy -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter04

/-- A logarithm branch is injective on its domain because exponentiation recovers the input. -/
theorem branchInjective {Z : Type} (domain : Z → Prop) (exp log : Z → Z)
    (h : ∀ z, domain z → exp (log z) = z) (x y : Z)
    (hx : domain x) (hy : domain y) (e : log x = log y) : x = y := by
  exact (h x hx).symm.trans ((congrArg exp e).trans (h y hy))

/-- Branches with values in a common injectivity region of the exponential
must coincide pointwise on the overlap. -/
theorem branchAgreement {Z : Type} (exp f g : Z → Z) (region : Z → Prop)
    (inj : ∀ a b, region a → region b → exp a = exp b → a = b)
    (z : Z) (hf : exp (f z) = z) (hg : exp (g z) = z)
    (rf : region (f z)) (rg : region (g z)) : f z = g z :=
  inj _ _ rf rg (hf.trans hg.symm)

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter04
