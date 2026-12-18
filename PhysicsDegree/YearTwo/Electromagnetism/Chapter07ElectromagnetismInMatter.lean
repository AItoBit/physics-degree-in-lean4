import Std

/-! # Electromagnetism in Matter -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter07

/-- In a linear dielectric, collecting vacuum and polarization terms gives permittivity. -/
theorem displacement (e eps chi : Rat) :
    eps*e+eps*chi*e=eps*(1+chi)*e := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter07
