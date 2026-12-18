import Std

/-! # Photons and Matter Waves -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter06

/-- Combining photon energy and the wave relation eliminates frequency. -/
theorem photonEnergy (h f wavelength c : Rat) :
    (f*wavelength=c) → (h*f)*wavelength=h*c := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter06
