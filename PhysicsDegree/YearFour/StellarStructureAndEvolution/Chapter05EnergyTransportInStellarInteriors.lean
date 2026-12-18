import Std

/-! # Energy Transport in Stellar Interiors -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter05

/-- In a diffusion model the flux reverses when the temperature gradient reverses. -/
theorem fluxReversal (conductivity gradient : Rat) :
    -conductivity*(-gradient) = -(-conductivity*gradient) := by grind

/-- Conservation of luminosity through concentric shells gives
an inverse-square flux relation when radius doubles. -/
theorem shellFlux (r f g : Rat) (h : r^2*f = (2*r)^2*g) :
    r^2*(f-4*g) = 0 := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter05
