import Std

/-! # Basic Electromagnetic and Wave Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter01

/-- The squared amplitude of a transverse field is unchanged by a quarter turn. -/
theorem transverseRotation (x y : Rat) :
    (-y)*(-y) + x*x = x*x + y*y := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter01
