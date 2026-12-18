import Std

/-! # Optical Instruments -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter03

/-- Successive signed lateral magnifications multiply. -/
theorem compoundMagnification (objectHeight intermediate image m₁ m₂ : Rat)
    (h₁ : intermediate = m₁ * objectHeight) (h₂ : image = m₂ * intermediate) :
    image = (m₂ * m₁) * objectHeight := by grind

/-- In a two-stage optical instrument, reciprocal signed magnifications restore
the original height (magnification, chapter PDF p. 7). -/
theorem reciprocalMagnifications (height mid image m n : Rat)
    (first : mid = m*height) (second : image = n*mid) (inv : n*m = 1) :
    image = height := by
  rw [compoundMagnification height mid image m n first second, inv]
  grind

end PhysicsDegree.YearThree.BScOptics.Chapter03
