import Std

/-! # Diffusion Equation -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08

/-- The explicit heat stencil leaves a spatially constant profile invariant. -/
theorem constantProfile (u r : Rat) :
    u+r*(u-2*u+u)=u := by grind

/-- The three-cell periodic explicit diffusion update conserves total mass. (Topic reference, chapter PDF p. 2.) -/
theorem periodicMass (a b c r : Rat) :
    (a+r*(b+c-2*a))+(b+r*(a+c-2*b))+(c+r*(a+b-2*c))=a+b+c := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08
