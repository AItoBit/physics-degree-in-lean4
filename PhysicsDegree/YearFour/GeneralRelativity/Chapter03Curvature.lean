import Std

/-! # Curvature -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter03

/-- Antisymmetry in the last curvature slots forces diagonal components to vanish. -/
theorem diagonalCurvature {I : Type} (r : I → I → Rat)
    (h : ∀ i j, r i j = -r j i) (i : I) : r i i = 0 := by
  have hi := h i i
  grind

/-- The algebraic Bianchi identity and antisymmetry determine the
difference between two permuted curvature components. -/
theorem cyclicDifference (a b c d : Rat) (cyclic : a+b+c = 0)
    (swap : d = -b) : a-d = -c := by grind

end PhysicsDegree.YearFour.GeneralRelativity.Chapter03
