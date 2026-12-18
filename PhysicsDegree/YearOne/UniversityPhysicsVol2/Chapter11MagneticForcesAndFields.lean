import Std

/-! # Magnetic Forces and Fields -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter11

/-- The planar magnetic force in a normal field does no work. -/
theorem magneticPower (q b x y : Rat) :
    x*(q*y*b)+y*(-q*x*b)=0 := by grind

/-- In three dimensions the magnetic component of the Lorentz force is perpendicular to velocity. -/
theorem lorentzOrthogonal (x y z a b c q : Rat)
    : x*(q*(y*c-z*b))+y*(q*(z*a-x*c))+z*(q*(x*b-y*a))=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter11
