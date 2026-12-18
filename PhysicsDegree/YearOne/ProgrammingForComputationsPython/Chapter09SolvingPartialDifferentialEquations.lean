import Std

/-! # Solving Partial Differential Equations -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter09

/-- The explicit diffusion stencil fixes a linear temperature profile. -/
theorem heatStencil (x d r : Rat) :
    x+r*((x-d)-2*x+(x+d))=x := by grind

/-- Opposite diffusion updates conserve total heat in an isolated pair of cells. -/
theorem conservativeExchange (u v r : Rat)
    : (u+r*(v-u))+(v+r*(u-v))=u+v := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter09
