import Std

/-! # Diffraction -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter04

/-- Consecutive grating orders have path difference spacing one wavelength. -/
theorem orderSpacing (m wavelength : Rat) :
    (m+1)*wavelength-m*wavelength=wavelength := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter04
