import Std

/-! # Gravitation -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter13

/-- Under the inverse square law, doubling nonzero distance quarters the force. -/
theorem inverseSquareScaling (r f g : Rat) (hr : r ≠ 0) (h : f*r^2=g*(2*r)^2) : f=4*g := by
  have prod : (f-4*g)*r*r = 0 := by grind
  have h₁ := (Rat.mul_eq_zero.mp prod).resolve_right hr
  have h₂ := (Rat.mul_eq_zero.mp h₁).resolve_right hr
  grind

/-- Equating radial acceleration to inverse-square gravity gives the circular orbit scaling. -/
theorem orbitalSpeed (v r a g : Rat)
    (h : a*r=v^2) (k : a*r^2=g) : v^2*r=g := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter13
