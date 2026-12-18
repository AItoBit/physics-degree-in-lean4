import Std

/-! # Diffraction -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter04

/-- Consecutive grating orders have path difference spacing one wavelength. -/
theorem orderSpacing (m wavelength : Rat) :
    (m+1)*wavelength-m*wavelength=wavelength := by grind

/-- Two diffraction orders give an angular separation law for their sines. (Topic reference, chapter PDF p. 1.) -/
theorem gratingSeparation (d x y m n w : Rat) :
    d*x=m*w → d*y=n*w → d*(x-y)=(m-n)*w := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter04
