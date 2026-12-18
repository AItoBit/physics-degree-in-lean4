import Std

/-! # The Navier Stokes Equation -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter03

/-- The planar Poiseuille velocity profile has constant second difference. -/
theorem poiseuilleProfile (a r y h : Rat) :
    a*(r^2 - (y+h)^2) - 2*a*(r^2 - y^2) + a*(r^2 - (y-h)^2) =
    -2*a*h^2 := by grind

/-- Chapter PDF p. 14. The no-slip conditions at opposite walls
eliminate the linear term in the integrated quadratic profile. -/
theorem wallConditions (a b c h : Rat) (gap : h ≠ 0)
    (top : a*h^2 + b*h + c = 0) (bottom : a*(-h)^2 + b*(-h) + c = 0) :
    b = 0 ∧ c = -a*h^2 := by
  have hz : b*h = 0 := by grind
  have hb : b = 0 := (Rat.mul_eq_zero.mp hz).resolve_right gap
  grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter03
