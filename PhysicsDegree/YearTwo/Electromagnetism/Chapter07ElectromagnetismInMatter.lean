import Std

/-! # Electromagnetism in Matter -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter07

/-- In a linear dielectric, collecting vacuum and polarization terms gives permittivity. -/
theorem displacement (e eps chi : Rat) :
    eps*e+eps*chi*e=eps*(1+chi)*e := by grind

/-- Continuity of normal displacement determines the electric field jump from the polarization jump. (Topic reference, chapter PDF p. 1.) -/
theorem fieldJump (e f p q eps : Rat) :
    eps*e+p=eps*f+q → eps*(e-f)=q-p := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter07
