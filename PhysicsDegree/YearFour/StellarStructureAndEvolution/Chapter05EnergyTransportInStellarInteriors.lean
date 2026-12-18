import Std

/-! # Energy Transport in Stellar Interiors -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter05

/-- In a diffusion model the flux reverses when the temperature gradient reverses. -/
theorem fluxReversal (conductivity gradient : Rat) :
    -conductivity*(-gradient) = -(-conductivity*gradient) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter05
