import Std

/-! # Magnetostatics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter03

/-- The planar magnetic force is perpendicular to the current element. -/
theorem magneticOrthogonality (i x y b : Rat) :
    x*(i*y*b)+y*(-i*x*b)=0 := by grind

/-- Two directed segments in a uniform transverse field exert the same total force as their chord. (Topic reference, chapter PDF p. 17.) -/
theorem wireForceBalance (i b x y u v : Rat) :
    i*y*b+i*v*b=i*(y+v)*b ∧ -i*x*b-i*u*b= -i*(x+u)*b := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter03
