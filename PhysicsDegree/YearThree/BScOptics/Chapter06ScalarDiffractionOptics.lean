import Std

/-! # Scalar Diffraction Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter06

/-- Two equal diffraction contributions separated by half a cycle cancel in both quadratures. -/
theorem oppositePhasors (x y : Rat) :
    (x + -x, y + -y) = ((0 : Rat), (0 : Rat)) := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter06
