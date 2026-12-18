import Std

/-! # Scalar Diffraction Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter06

/-- Two equal diffraction contributions separated by half a cycle cancel in both quadratures. -/
theorem oppositePhasors (x y : Rat) :
    (x + -x, y + -y) = ((0 : Rat), (0 : Rat)) := by
  apply Prod.ext <;> simp only <;> grind

/-- Three coherent contributions of equal amplitude give nine times the
individual intensity (superposition, chapter PDF p. 14). -/
theorem threeAlignedContributions (x y : Rat) :
    (x+x+x)^2 + (y+y+y)^2 = 9*(x^2+y^2) := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter06
