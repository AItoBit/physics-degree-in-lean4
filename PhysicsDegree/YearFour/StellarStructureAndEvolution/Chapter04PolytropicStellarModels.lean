import Std

/-! # Polytropic Stellar Models -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter04

/-- For polytropic index one the pressure scales quadratically in density. -/
theorem indexOne (k density scale : Rat) :
    k*(scale*density)^2 = scale^2*(k*density^2) := by grind

/-- The index-one pressure jump factors into the density jump and sum. -/
theorem polytropicJump (k x y : Rat) :
    k*x^2-k*y^2 = k*(x-y)*(x+y) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter04
