import Std

/-! # Optical Instruments -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter03

/-- Successive signed lateral magnifications multiply. -/
theorem compoundMagnification (objectHeight intermediate image m₁ m₂ : Rat)
    (h₁ : intermediate = m₁ * objectHeight) (h₂ : image = m₂ * intermediate) :
    image = (m₂ * m₁) * objectHeight := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter03
