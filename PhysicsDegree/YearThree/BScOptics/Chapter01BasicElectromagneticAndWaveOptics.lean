import Std

/-! # Basic Electromagnetic and Wave Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter01

/-- The squared amplitude of a transverse field is unchanged by a quarter turn. -/
theorem transverseRotation (x y : Rat) :
    (-y)*(-y) + x*x = x*x + y*y := by grind

/-- Phasor multiplication scales the squared field amplitude by the squared
modulus of the multiplier (complex notation, chapter PDF p. 1). -/
theorem phasorAmplitude (x y a b : Rat) :
    (a*x-b*y)^2 + (a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter01
