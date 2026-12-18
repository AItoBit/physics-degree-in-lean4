import Std

/-! # Cosmology -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter08

/-- Successive cosmological wavelength stretch factors multiply. -/
theorem compoundedRedshift (z₁ z₂ : Rat) :
    (1+z₁)*(1+z₂) - 1 = z₁ + z₂ + z₁*z₂ := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter08
