import Std

/-! # Cosmology -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter08

/-- Successive cosmological wavelength stretch factors multiply. -/
theorem compoundedRedshift (z₁ z₂ : Rat) :
    (1+z₁)*(1+z₂) - 1 = z₁ + z₂ + z₁*z₂ := by grind

/-- Chapter PDF p. 6, Eqs. (8.26)-(8.27). A traceless isotropic
stress tensor in three spatial dimensions fixes radiation pressure. -/
theorem radiationEquationOfState (rho p : Rat) (traceFree : -rho+p+p+p = 0) :
    3*p = rho := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter08
