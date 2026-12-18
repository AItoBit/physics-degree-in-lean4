import Std

/-! # Magnetostatics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter03

/-- The planar magnetic force is perpendicular to the current element. -/
theorem magneticOrthogonality (i x y b : Rat) :
    x*(i*y*b)+y*(-i*x*b)=0 := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter03
