import Std

/-! # Photons and Matter Waves -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter06

/-- Combining photon energy and the wave relation eliminates frequency. -/
theorem photonEnergy (h f wavelength c : Rat) :
    (f*wavelength=c) → (h*f)*wavelength=h*c := by grind

/-- The stopping potential satisfies the energy balance at the photoelectric endpoint. (Topic reference, chapter PDF p. 1.) -/
theorem stoppingPotential (q v h f w : Rat) :
    q*v=h*f-w → q*v+w=h*f := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter06
