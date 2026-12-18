import Std

/-! # Curvature -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter03

/-- Antisymmetry in the last curvature slots forces diagonal components to vanish. -/
theorem diagonalCurvature {I : Type} (r : I → I → Rat)
    (h : ∀ i j, r i j = -r j i) (i : I) : r i i = 0 := by
  have hi := h i i
  grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter03
