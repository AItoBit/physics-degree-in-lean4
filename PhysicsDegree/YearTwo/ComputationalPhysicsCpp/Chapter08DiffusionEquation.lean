import Std

/-! # Diffusion Equation -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08

/-- The explicit heat stencil leaves a spatially constant profile invariant. -/
theorem constantProfile (u r : Rat) :
    u+r*(u-2*u+u)=u := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08
